import Canon.Lemmas.FloerLinks.Detection.Start.Proofs.ThickSurface
import Canon.Lemmas.Knot.MilnorFibreCharts
import Canon.Lemmas.Links2.Proofs.Sutured.DecoratedPiece
import Canon.Lemmas.Surface.KernelCovering
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.Outside
import Canon.Published2.SuturedManifold.SeifertComplement

/-!
# Thick surfaces and complements of Seifert surfaces

The proofs cut the sphere along a thick Seifert surface of a knot, the part `height ≤ 0` of space
(`FloerLinks.Detection.IsThickSurface`). The official notion is the sutured manifold that is left
when a thickened Seifert surface is removed. If a piece of the sphere is such a complement, of a
connected Seifert surface, then its height and sign are those of a thick surface of a knot exactly
when the piece is taut and its suture is in the class of the knot.

## Main results

* `Published2.Links.ThickSurface.range_thickening`: what a piece leaves out is the thickened
  surface.
* `Published2.Links.ThickSurface.exists_loops_part`: either part of the boundary carries its loops.
* `Published2.Links.ThickSurface.isThickSurface_iff`
-/

open scoped Manifold ContDiff Topology unitInterval
open Set Function

noncomputable section

namespace Published2.Links.ThickSurface

open Published2.SuturedManifold Canon.Sutured Canon.Chartwise

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : _root_.Sutured.SuturedManifold o}
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {o₀ : Manifold.Orientation (𝓡 3) N} {n : ℕ}
  {L : Knot.Link (𝓡 3) N n} {F : Set N} {j : M → N} {P : Piece N}
  {h : F × Icc (-1 : ℝ) 1 → N}

omit [IsManifold (𝓡 3) ∞ N] in
/-- The inner part of a thickened surface is dense. -/
theorem mem_closure_inner (hF : L.IsSeifertSurface F) (p : F × Icc (-1 : ℝ) 1) :
    p ∈ closure {q : F × Icc (-1 : ℝ) 1 | (q.1 : N) ∉ L.carrier ∧ |(q.2 : ℝ)| < 1} := by
  rw [show {q : F × Icc (-1 : ℝ) 1 | (q.1 : N) ∉ L.carrier ∧ |(q.2 : ℝ)| < 1} =
    {x : F | (x : N) ∉ L.carrier} ×ˢ {s : Icc (-1 : ℝ) 1 | |(s : ℝ)| < 1} from rfl, closure_prod_eq]
  refine ⟨?_, ?_⟩
  · by_cases hp : (p.1 : N) ∈ L.carrier
    · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
      refine closure_mono (fun x hx => ?_) ((hF.2.2.1 _ hp).mem_closure_diff hp)
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
    · exact subset_closure hp
  · rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    refine closure_mono (s := Ioo (-1 : ℝ) 1) (fun x hx => ?_) ?_
    · exact ⟨⟨x, hx.1.le, hx.2.le⟩, abs_lt.2 hx, rfl⟩
    · rw [closure_Ioo (by norm_num)]
      exact p.2.2

omit [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [T2Space M] [IsManifold (𝓡 3) ∞ N] in
/-- The part outside the complement of a Seifert surface is the thickened surface. -/
theorem range_thickening [T2Space N] (hP : IsCompactSide P.height) (hF : L.IsSeifertSurface F)
    (hh : Topology.IsEmbedding h) (hj : range j = {y | 0 ≤ P.height y})
    (hr : range j = (h '' {p | (p.1 : N) ∉ L.carrier ∧ |(p.2 : ℝ)| < 1})ᶜ) :
    range h = {y | P.height y ≤ 0} := by
  have hneg : {y | P.height y < 0} = h '' {p | (p.1 : N) ∉ L.carrier ∧ |(p.2 : ℝ)| < 1} := by
    rw [← compl_inj_iff, ← hr, hj]
    ext y
    simp
  have : CompactSpace F := isCompact_iff_compactSpace.1 hF.1
  refine Subset.antisymm ?_ fun y hy => ?_
  · rintro _ ⟨p, rfl⟩
    have h1 := image_closure_subset_closure_image hh.continuous
      (mem_image_of_mem h (mem_closure_inner hF p))
    rw [← hneg] at h1
    exact closure_minimal (fun y hy => le_of_lt hy)
      (isClosed_le hP.contMDiff.continuous continuous_const) h1
  · have h1 : y ∈ closure {y | P.height y < 0} := by
      rcases lt_or_eq_of_le (show P.height y ≤ 0 from hy) with h0 | h0
      · exact subset_closure h0
      · exact hP.zero_mem_closure_neg h0
    rw [hneg] at h1
    exact closure_minimal (image_subset_range _ _) (isCompact_range hh.continuous).isClosed h1

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- In a thickened surface, a set that contains one of the copies of the surface and that can be
pushed along itself to that copy is path connected and carries the loops. -/
theorem exists_loops [PathConnectedSpace F] (hh : Topology.IsEmbedding h) (s₀ : Icc (-1 : ℝ) 1)
    {A : Set N} (h1 : ∀ x, h (x, s₀) ∈ A) (h2 : ∀ y ∈ A, ∃ x, JoinedIn A (h (x, s₀)) y) :
    IsPathConnected A ∧ ∃ b ∈ A, ∀ p : Path b b, range p ⊆ range h →
      ∃ q : Path b b, range q ⊆ A ∧ ∃ G : Path.Homotopy p q, range G ⊆ range h := by
  obtain ⟨x₀⟩ : Nonempty F := inferInstance
  refine ⟨⟨h (x₀, s₀), h1 x₀, fun {y} hy => ?_⟩, h (x₀, s₀), h1 x₀, fun p hp => ?_⟩
  · obtain ⟨x, hx⟩ := h2 y hy
    obtain ⟨p⟩ := PathConnectedSpace.joined x₀ x
    exact JoinedIn.trans ⟨p.map (f := fun x => h (x, s₀)) (hh.continuous.comp (by fun_prop)),
      fun t => h1 _⟩ hx
  · let e := hh.toHomeomorph
    let p' : C(I, F × Icc (-1 : ℝ) 1) :=
      ⟨fun t => e.symm ⟨p t, hp (mem_range_self t)⟩, e.symm.continuous.comp (by fun_prop)⟩
    have hp' : ∀ t, h (p' t) = p t := fun t => congrArg Subtype.val (e.apply_symm_apply _)
    have he : ∀ t, p t = h (x₀, s₀) → p' t = (x₀, s₀) := fun t ht =>
      hh.injective ((hp' t).trans ht)
    let m : I × I → Icc (-1 : ℝ) 1 := fun u =>
      ⟨(1 - u.1 : ℝ) * (p' u.2).2 + u.1 * s₀, (convex_Icc (-1 : ℝ) 1) (p' u.2).2.2 s₀.2
        (sub_nonneg.2 u.1.2.2) u.1.2.1 (by ring)⟩
    have hm : Continuous m := by fun_prop
    refine ⟨⟨⟨fun t => h ((p' t).1, s₀), hh.continuous.comp (by fun_prop)⟩, ?_, ?_⟩, ?_,
      ⟨⟨⟨fun u => h ((p' u.2).1, m u), hh.continuous.comp (by fun_prop)⟩, fun t => ?_,
        fun t => ?_⟩, fun u t ht => ?_⟩, ?_⟩
    · simp [he 0 p.source]
    · simp [he 1 p.target]
    · rintro _ ⟨t, rfl⟩
      exact h1 _
    · exact (congrArg h (show ((p' t).1, m (0, t)) = p' t from
        Prod.ext rfl (Subtype.ext (by simp [m])))).trans (hp' t)
    · exact congrArg h (Prod.ext rfl (Subtype.ext (by simp [m])))
    · have hpt : p t = h (x₀, s₀) := by
        rcases ht with rfl | rfl
        exacts [p.source, p.target]
      refine Eq.trans (congrArg h (Prod.ext ?_ (Subtype.ext ?_))) hpt.symm
      · simp [he t hpt]
      · simp only [m, he t hpt]
        ring
    · rintro _ ⟨u, rfl⟩
      exact mem_range_self _

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] in
/-- The points of an annulus are joined in it along the lines across it. -/
theorem joinedIn_collar (hj : Continuous j) {S : Set N} (i : Fin γ.numAnnuli) (z : Circle)
    {a t : ℝ} (hS : ∀ u ∈ uIcc a t, j (γ.collar i (z, u)) ∈ S) :
    JoinedIn S (j (γ.collar i (z, a))) (j (γ.collar i (z, t))) := by
  have hc : Continuous fun u : ℝ => j (γ.collar i (z, u)) :=
    hj.comp ((γ.collar i).contMDiff.continuous.comp (by fun_prop))
  exact (((convex_uIcc a t).isPathConnected ⟨a, left_mem_uIcc⟩).image hc).joinedIn _
    (mem_image_of_mem _ left_mem_uIcc) _ (mem_image_of_mem _ right_mem_uIcc) |>.mono
    (image_subset_iff.2 hS)

/-- Either signed part of the boundary of the complement of a connected Seifert surface is path
connected and carries the loops of the thickened surface, which is path connected. -/
theorem exists_loops_part [T2Space N] (hF : IsConnected F) (hS : IsSeifertComplement γ o₀ L F j)
    (hc : γ.IsSideCopy o₀ P.height P.sign j) (b : Bool) :
    IsPathConnected {y | P.height y ≤ 0} ∧
      IsPathConnected {y | P.height y = 0 ∧ 0 ≤ (bif b then 1 else -1) * P.sign y} ∧
      ∃ x ∈ {y | P.height y = 0 ∧ 0 ≤ (bif b then 1 else -1) * P.sign y},
        ∀ p : Path x x, range p ⊆ {y | P.height y ≤ 0} →
          ∃ q : Path x x, range q ⊆ {y | P.height y = 0 ∧ 0 ≤ (bif b then 1 else -1) * P.sign y} ∧
            ∃ G : Path.Homotopy p q, range G ⊆ {y | P.height y ≤ 0} := by
  obtain ⟨hFS, -, h, hh, -, hr, hp, hm⟩ := hS
  obtain ⟨x₀, hx₀⟩ := hF.nonempty
  obtain ⟨g, b', -, hgb⟩ := hFS.2.2.2 x₀ hx₀
  have := (hgb.of_homeomorph
    (Homeomorph.setCongr (hF.isPreconnected.connectedComponentIn hx₀))).pathConnectedSpace
  have : PathConnectedSpace (Icc (-1 : ℝ) 1) :=
    isPathConnected_iff_pathConnectedSpace.1 ((convex_Icc _ _).isPathConnected ⟨0, by norm_num⟩)
  have hj := hc.contMDiff.continuous
  rw [← range_thickening P.isCompactSide hFS hh hc.range_eq hr]
  refine ⟨isPathConnected_range hh.continuous, ?_⟩
  cases b
  · rw [show {y | P.height y = 0 ∧ 0 ≤ (bif false then 1 else -1) * P.sign y} =
      j '' negativePart γ by rw [Sutured.image_negativePart hc]; ext; simp]
    refine exists_loops hh ⟨-1, by norm_num⟩
      (fun x => image_mono subset_union_left (hm.superset ⟨_, rfl, rfl⟩)) ?_
    have hR : ∀ x ∈ γ.rMinus, ∃ y, j x = h (y, ⟨-1, by norm_num⟩) := fun x hx => by
      obtain ⟨⟨y, s⟩, hs, hy⟩ := hm.subset (mem_image_of_mem j hx)
      exact ⟨y, by rw [← hy, show s = ⟨-1, by norm_num⟩ from Subtype.ext hs]⟩
    rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨y, hy⟩ := hR x hx
      exact ⟨y, hy ▸ JoinedIn.refl ⟨x, Or.inl hx, rfl⟩⟩
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy⟩ := hR (γ.collar i (z, -1)) ((γ.mem_rMinus_iff i _).2 le_rfl)
      refine ⟨y, hy ▸ joinedIn_collar hj i z fun u hu => ?_⟩
      rw [uIcc_of_le ht.1] at hu
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, _, ⟨hu.1, hu.2.trans ht.2⟩, rfl⟩), rfl⟩
  · rw [show {y | P.height y = 0 ∧ 0 ≤ (bif true then 1 else -1) * P.sign y} =
      j '' positivePart γ by rw [Sutured.image_positivePart hc]; ext; simp]
    refine exists_loops hh ⟨1, by norm_num⟩
      (fun x => image_mono subset_union_left (hp.superset ⟨_, rfl, rfl⟩)) ?_
    have hR : ∀ x ∈ γ.rPlus, ∃ y, j x = h (y, ⟨1, by norm_num⟩) := fun x hx => by
      obtain ⟨⟨y, s⟩, hs, hy⟩ := hp.subset (mem_image_of_mem j hx)
      exact ⟨y, by rw [← hy, show s = ⟨1, by norm_num⟩ from Subtype.ext hs]⟩
    rintro _ ⟨x, hx | hx, rfl⟩
    · obtain ⟨y, hy⟩ := hR x hx
      exact ⟨y, hy ▸ JoinedIn.refl ⟨x, Or.inl hx, rfl⟩⟩
    · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨y, hy⟩ := hR (γ.collar i (z, 1)) ((γ.mem_rPlus_iff i _).2 le_rfl)
      refine ⟨y, hy ▸ joinedIn_collar hj i z fun u hu => ?_⟩
      rw [uIcc_of_ge ht.2] at hu
      exact ⟨_, Or.inr (mem_iUnion.2 ⟨i, _, ⟨ht.1.trans hu.1, hu.2⟩, rfl⟩), rfl⟩

omit [IsManifold (𝓡 3) ∞ N] in
/-- A piece with the same height and the same signs on the edge as a taut one is taut. -/
theorem isTaut_congr {P' : Piece N} (hP : P'.IsTaut) (hh : P'.height = P.height)
    (hs : ∀ y, P.height y = 0 → (0 < P'.sign y ↔ 0 < P.sign y) ∧ (P'.sign y = 0 ↔ P.sign y = 0)) :
    P.IsTaut := by
  have hp : P'.rPlus = P.rPlus := by
    ext y
    simp only [Piece.rPlus, hh, mem_ofPred_eq, and_congr_right_iff]
    intro h0
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq, (hs y h0).1, eq_comm, (hs y h0).2, eq_comm]
  have hm : P'.rMinus = P.rMinus := by
    ext y
    simp only [Piece.rMinus, hh, mem_ofPred_eq, and_congr_right_iff]
    intro h0
    rw [← not_lt, ← not_lt, (hs y h0).1]
  have hd : P'.side = P.side := by rw [Piece.side, Piece.side, hh]
  refine ⟨hh ▸ hP.spheresBoundBalls, hp ▸ hm ▸ hP.balanced, fun g hg => ?_⟩
  have := hP.chi_le g ⟨hg.contMDiff, hh ▸ hg.regular, hh ▸ hg.transverse, fun y hy => ?_,
    fun y hy => ?_, hd ▸ hg.not_sphere⟩
  · rwa [hd, hp] at this
  · rw [hh] at hy
    rw [hg.zero_iff y hy, (hs y hy).2]
  · rw [hh] at hy
    rw [hg.pos_iff y hy, (hs y hy).1]

open Canon (SphereThree toSphereThree ofSphereThree)
open FloerLinks.Detection (IsThickSurface)

variable {o₀ : Manifold.Orientation (𝓡 3) SphereThree} {L : Knot.Link (𝓡 3) SphereThree n}
  {F : Set SphereThree} {j : M → SphereThree} {P : Piece SphereThree} {K : Canon.Knot}

/-- Connected sutures are a single one. -/
theorem exists_sutures_eq (hc : IsConnected (sutures γ)) :
    ∃ i, sutures γ = range (γ.suture i) := by
  obtain ⟨x, hx⟩ := hc.nonempty
  obtain ⟨i, z, rfl⟩ := mem_iUnion.1 hx
  exact ⟨i, by rw [← Sutured.connectedComponentIn_sutures γ i z,
    hc.isPreconnected.connectedComponentIn hx]⟩

/-- The image of a knot is connected. -/
theorem isConnected_sphereImage (K : Canon.Knot) : IsConnected K.1.sphereImage := by
  obtain ⟨L, hL : L.numComponents = 1⟩ := K
  have : Unique (Fin L.numComponents) := hL ▸ inferInstance
  show IsConnected (toSphereThree '' ⨆ i, range (L.curve i))
  rw [iSup_unique]
  exact (isConnected_range (L.smooth _).continuous).image _
    Canon.continuous_toSphereThree.continuousOn

/-- **Thick surfaces of knots are removed Seifert surfaces.** Let a piece of the sphere, with
nothing to fill and the point at infinity inside, be by the map `j` the official complement of a
connected Seifert surface `F`. Its height and sign, read in space, are those of a thick surface of
the knot `K` exactly when the piece is taut and its suture is in the class of `K`. -/
theorem isThickSurface_iff (hF : IsConnected F) (hS : IsSeifertComplement γ o₀ L F j)
    (hc : γ.IsSideCopy o₀ P.height P.sign j) (hf : P.filled = ∅)
    (hn : 0 < P.height SphereThree.northPole) :
    IsThickSurface K (fun x => P.height (toSphereThree x)) (fun x => P.sign (toSphereThree x)) ↔
      P.IsTaut ∧ _root_.Knot.AmbientIsotopic K.1.sphereImage (j '' sutures γ) := by
  have hV : ∀ y, P.height y ≤ 0 → y ≠ SphereThree.northPole := fun y hy h0 => by
    subst h0
    exact hy.not_gt hn
  have hto : ∀ y, P.height y ≤ 0 → toSphereThree (ofSphereThree y) = y := fun y hy =>
    Canon.toSphereThree_ofSphereThree (hV y hy)
  constructor
  · intro h
    obtain ⟨P', hT, -, -, -, hh, -, hs⟩ := h.exists_piece
    refine ⟨isTaut_congr hT (funext fun y => ?_) fun y hy => ?_, ?_⟩
    · by_cases hy : y = SphereThree.northPole
      · subst hy
        exact tendsto_nhds_unique ((P'.isCompactSide.contMDiff.continuous.tendsto _).comp
          Canon.tendsto_toSphereThree_cocompact) (((P.isCompactSide.contMDiff.continuous.tendsto
          _).comp Canon.tendsto_toSphereThree_cocompact).congr fun x => (hh x).symm)
      · rw [← Canon.toSphereThree_ofSphereThree hy]
        exact hh _
    · rw [← hto y hy.le]
      exact hs _ (by rwa [hto y hy.le])
    · obtain ⟨g, -, -, hr, hi⟩ := h.exists_suture
      rwa [Sutured.image_sutures hc, show {y | P.height y = 0 ∧ P.sign y = 0} =
        range fun z => toSphereThree (g z) by
          rw [range_comp' toSphereThree g, hr]
          ext y
          refine ⟨fun hy => ⟨ofSphereThree y, ?_, hto y hy.1.le⟩, ?_⟩
          · simpa only [mem_ofPred_eq, hto y hy.1.le] using hy
          · rintro ⟨x, hx, rfl⟩
            exact hx]
  · rintro ⟨hT, hi⟩
    have hsut : IsConnected (j '' sutures γ) := by
      obtain ⟨Φ, -, -, hΦ⟩ := hi
      exact hΦ ▸ (isConnected_sphereImage K).image _ (Φ 1).continuous.continuousOn
    obtain ⟨i, hi'⟩ := exists_sutures_eq ⟨hsut.nonempty.of_image,
      hc.isEmbedding.isInducing.isPreconnected_image.1 hsut.isPreconnected⟩
    have hch := FloerLinks.Detection.comp_toSphereThree P.isCompactSide.contMDiff
    have hcs := FloerLinks.Detection.comp_toSphereThree P.contMDiff_sign
    refine ⟨hch.1, hcs.1, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hcp : IsCompact {y | P.height y ≤ 0} :=
        (isClosed_le P.isCompactSide.contMDiff.continuous continuous_const).isCompact
      exact Canon.isOpenEmbedding_toSphereThree.isInducing.isCompact_preimage' hcp
        fun y hy => ⟨_, hto y hy⟩
    · intro x hx h0
      obtain ⟨v, hv⟩ := DFunLike.ne_iff.1 (P.isCompactSide.regular _ hx)
      have hs : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (toSphereThree x)) := by
        let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
          mfderiv (𝓡 3) 𝓘(ℝ, ℝ) P.height (toSphereThree x)
        have hv' : D v ≠ 0 := hv
        intro r
        exact ⟨((show ℝ from r) / D v) • v, (D.map_smul _ _).trans (div_mul_cancel₀ _ hv')⟩
      obtain ⟨u, hu⟩ := hch.2 x hs (1 : ℝ)
      rw [h0] at hu
      exact zero_ne_one hu
    · intro x hx hs
      exact (FloerLinks.Detection.comp_toSphereThree (P.isCompactSide.contMDiff.prodMk_space
        P.contMDiff_sign)).2 x (P.transverse _ hx (by rw [hs]; simp))
    · have hz : ∀ z, P.height (j (γ.suture i z)) = 0 ∧ P.sign (j (γ.suture i z)) = 0 := fun z =>
        (Sutured.image_sutures hc).subset (mem_image_of_mem j (hi'.superset ⟨z, rfl⟩))
      have hr : (fun z => toSphereThree (ofSphereThree (j (γ.suture i z)))) =
          fun z => j (γ.suture i z) := funext fun z => hto _ (hz z).1.le
      refine ⟨fun z => ofSphereThree (j (γ.suture i z)),
        Canon.contMDiffOn_ofSphereThree.comp_contMDiff (hc.contMDiff.comp
          ((γ.collar i).contMDiff.comp (contMDiff_id.prodMk contMDiff_const)))
          fun z => hV _ (hz z).1.le, fun a b hab => ?_, ?_, ?_⟩
      · have h1 := congrArg toSphereThree hab
        rw [hto _ (hz a).1.le, hto _ (hz b).1.le] at h1
        exact congrArg Prod.fst ((γ.collar_isEmbedding i).injective (hc.isEmbedding.injective h1))
      · ext x
        constructor
        · rintro ⟨z, rfl⟩
          simpa only [mem_ofPred_eq, hto _ (hz z).1.le] using hz z
        · intro hx
          obtain ⟨y, hy, hyx⟩ := (Sutured.image_sutures hc).superset hx
          obtain ⟨z, rfl⟩ := hi'.subset hy
          exact ⟨z, (congrArg ofSphereThree hyx).trans (Canon.ofSphereThree_toSphereThree x)⟩
      · rw [hr, range_comp' j, ← hi']
        exact hi
    · refine ⟨P, hT, ?_, ?_, hf, fun x => rfl, hn, fun x _ => ⟨Iff.rfl, Iff.rfl⟩⟩
      · have h1 := (exists_loops_part hF hS hc true).2.1.isConnected
        have h2 := (exists_loops_part hF hS hc false).2.1.isConnected
        have h3 : P.edge = {y | P.height y = 0 ∧ 0 ≤ (bif true then 1 else -1) * P.sign y} ∪
            {y | P.height y = 0 ∧ 0 ≤ (bif false then 1 else -1) * P.sign y} := by
          ext y
          simp only [Piece.edge, mem_ofPred_eq, mem_union, ← and_or_left, cond_true, cond_false]
          exact ⟨fun h => ⟨h, by simpa using le_total 0 (P.sign y)⟩, fun h => h.1⟩
        rw [h3]
        obtain ⟨_, x, hx, rfl⟩ := hsut.nonempty
        have hx' := (Sutured.image_sutures hc).subset (mem_image_of_mem j hx)
        exact h1.union ⟨j x, ⟨hx'.1, by simp [hx'.2]⟩, ⟨hx'.1, by simp [hx'.2]⟩⟩ h2
      · have h := hsut.nonempty
        rwa [Sutured.image_sutures hc] at h
    · intro b
      refine FloerLinks.Detection.exists_part_of_inverse (g := ofSphereThree)
        (g' := toSphereThree) (f := P.height) (s := P.sign)
        (Canon.contMDiffOn_ofSphereThree.continuousOn.mono fun y hy => hV y hy)
        Canon.continuous_toSphereThree.continuousOn
        (fun y hy => by rw [hto y hy]; simp [show P.height y ≤ 0 from hy])
        (fun x hx => ⟨hx, Canon.ofSphereThree_toSphereThree x⟩) b fun a ha => ?_
      obtain ⟨h1, h2, h3⟩ := exists_loops_part hF hS hc b
      exact ⟨_, Subset.rfl, h2, fun x h0 hs _ => ⟨h0, hs⟩,
        fun x hx => h1.joinedIn a ha x hx.1.le, h3⟩

end Published2.Links.ThickSurface
