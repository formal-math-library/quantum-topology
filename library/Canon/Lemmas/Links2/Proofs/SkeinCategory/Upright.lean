/-
Isotopies of the diagrams of the skein category go through diagrams with upward coupons.
-/
import Canon.Lemmas.Links2.Proofs.SkeinCategory.UprightPlacement
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Family
import Canon.Other.Proofs.Lemmas.Skein.SkeinDiagram.Motion

/-!
# Isotopies through diagrams with upward coupons

The coupons of the diagrams of the skein category in the proofs may lie in any way in `M × (0, 1)`;
those of official ribbon diagrams over a surface are upward. Every diagram is isotopic to one with
upward coupons, and diagrams with upward coupons that are isotopic are joined by smooth families of
such diagrams.

## Main definitions

* `Published2.Links.SkeinCategory.FixesFaces`, `Published2.Links.SkeinCategory.movedBy`: maps of a
  thickened surface which are the identity near the faces, and images of diagrams under them.
* `Published2.Links.SkeinCategory.IsUpright`: the coupons of a diagram are upward.
* `Published2.Links.SkeinCategory.UprightStep`: a smooth family of diagrams with upward coupons.

## Main results

* `Published2.Links.SkeinCategory.exists_isIsotopic_isUpright`: every diagram is isotopic to one
  with upward coupons.
* `Published2.Links.SkeinCategory.uprightStep_of_isotopyStep`,
  `Published2.Links.SkeinCategory.isIsotopic_iff_uprightStep`: isotopies between diagrams with
  upward coupons go through such diagrams.
-/

universe v u w

open CategoryTheory Set Filter Function RibbonGraphB
open Canon (SkeinObject SkeinDiagram CouponColour)
open Canon.Skein (RibbonPicture)
open Canon.SkeinDiagram (IsDiagramFamily)
open scoped ContDiff Topology Manifold

noncomputable section

namespace Published2.Links.SkeinCategory

section Motion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type w} [TopologicalSpace S]
  [ChartedSpace H S]

variable (I) in
/-- The map `g` of a thickened surface is an injective immersion and the identity near the faces. -/
structure FixesFaces (g : S × ℝ → S × ℝ) : Prop where
  contMDiff : ContMDiff (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) ∞ g
  injective : Injective g
  immersion : ∀ x, Injective (mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g x)
  exists_fixed : ∃ η : ℝ, 0 < η ∧ ∀ x, x.2 ∉ Icc η (1 - η) → g x = x

omit [FiniteDimensional ℝ E] in
/-- The composite of two such maps is one. -/
theorem FixesFaces.comp {f g : S × ℝ → S × ℝ} (hf : FixesFaces I f) (hg : FixesFaces I g) :
    FixesFaces I fun x => f (g x) where
  contMDiff := hf.contMDiff.comp hg.contMDiff
  injective := hf.injective.comp hg.injective
  immersion x := by
    rw [show (fun x => f (g x)) = f ∘ g from rfl, mfderiv_comp x
      (hf.contMDiff.mdifferentiableAt (by simp)) (hg.contMDiff.mdifferentiableAt (by simp))]
    exact (hf.immersion _).comp (hg.immersion x)
  exists_fixed := by
    obtain ⟨η, hη, h⟩ := hf.exists_fixed
    obtain ⟨η', hη', h'⟩ := hg.exists_fixed
    refine ⟨min η η', lt_min hη hη', fun x hx => ?_⟩
    have h1 : x.2 ∉ Icc η (1 - η) := fun hm =>
      hx ⟨(min_le_left _ _).trans hm.1, by linarith [hm.2, min_le_left η η']⟩
    have h2 : x.2 ∉ Icc η' (1 - η') := fun hm =>
      hx ⟨(min_le_right _ _).trans hm.1, by linarith [hm.2, min_le_right η η']⟩
    rw [h' x h2, h x h1]

omit [FiniteDimensional ℝ E] in
/-- The identity fixes the faces. -/
theorem FixesFaces.id : FixesFaces I fun x : S × ℝ => x where
  contMDiff := contMDiff_id
  injective := injective_id
  immersion x := by
    rw [show (fun x : S × ℝ => x) = _root_.id from rfl, mfderiv_id]
    exact injective_id
  exists_fixed := ⟨1, one_pos, fun _ _ => rfl⟩

variable [IsManifold I ∞ S] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {X Y : SkeinObject V I S}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] in
/-- A map which is the identity near the points of a column moves nothing of it. -/
theorem column_map_eq_self {Coupon : List (Canon.TangleEnd V) → List (Canon.TangleEnd V) → Type*}
    (Z : SkeinObject V I S) {J : Set ℝ} {g : S × ℝ → S × ℝ}
    (hg : ∀ i, ∀ h ∈ J, g =ᶠ[𝓝 ((Z.point i).proj, h)] _root_.id) :
    (Z.column Coupon J).map g = Z.column Coupon J := by
  refine Prod.ext ?_ (image_empty _)
  refine (image_congr ?_).trans (image_id' _)
  rintro _ ⟨i, h, hh, r, -, rfl⟩
  have hb : ∀ b : TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ), b.proj = ((Z.point i).proj, h) →
      tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g b = b := by
    rintro ⟨x, v⟩ (rfl : x = _)
    refine Bundle.TotalSpace.ext (hg i h hh).self_of_nhds (heq_of_eq ?_)
    show mfderiv (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g _ v = v
    rw [(hg i h hh).mfderiv_eq, mfderiv_id]
    rfl
  exact Prod.ext (hb _ rfl) (Prod.ext (hb _ rfl) rfl)

/-- The image of a diagram under a map which is the identity near the faces. -/
def movedBy (T : SkeinDiagram X Y) {g : S × ℝ → S × ℝ} (hg : FixesFaces I g) :
    SkeinDiagram X Y where
  graph := T.graph.map hg.contMDiff hg.injective hg.immersion
  free_end i b e h := by
    obtain ⟨η, hη, hfix⟩ := hg.exists_fixed
    show (g (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 0 ∨
      (g (T.graph.edge i ((b : ℕ) : ℝ)).proj).2 = 1
    rw [hfix _ fun hm => ?_]
    · exact T.free_end i b e h
    · rcases T.free_end i b e h with h0 | h1
      · linarith [hm.1]
      · linarith [hm.2]
  collar := by
    obtain ⟨η₀, h0, h1, hcol⟩ := T.collar
    obtain ⟨η, hη, hfix⟩ := hg.exists_fixed
    set ζ := min η₀ (η / 2) with hζ
    have hζ1 : ζ ≤ η₀ := min_le_left _ _
    have hζ2 : ζ ≤ η / 2 := min_le_right _ _
    have hfix' : ∀ x : S × ℝ, x.2 ∉ Ioo ζ (1 - ζ) → x.2 ∉ Icc η (1 - η) := fun x hx hm =>
      hx ⟨by linarith [hm.1], by linarith [hm.2]⟩
    have hev : ∀ x : S × ℝ, x.2 ∉ Ioo ζ (1 - ζ) → g =ᶠ[𝓝 x] _root_.id := fun x hx => by
      filter_upwards [(isClosed_Icc.preimage continuous_snd).isOpen_compl.mem_nhds
        (hfix' x hx)] with y hy
      exact hfix y hy
    refine ⟨ζ, lt_min h0 (half_pos hη), hζ1.trans_lt h1, ?_⟩
    rw [Canon.EmbeddedRibbonGraph.ofGraph_map, RibbonPicture.restrict_map,
      show g ⁻¹' {z | z.2 ∉ Ioo ζ (1 - ζ)} = {z | z.2 ∉ Ioo ζ (1 - ζ)} from Set.ext fun x =>
        ⟨fun hx => ?_, fun hx => ?_⟩, T.restrict_eq_of_le hζ1 h1 hcol, RibbonPicture.union,
      RibbonPicture.map, RibbonPicture.ribbons, RibbonPicture.coupons, image_union, image_union]
    · refine Prod.ext (congrArg₂ (· ∪ ·) ?_ ?_)
        (by simp [SkeinObject.column, RibbonPicture.coupons])
      · exact congrArg Prod.fst (column_map_eq_self X fun i h hh => hev _ fun hm => by
          linarith [hm.1, hh.2])
      · exact congrArg Prod.fst (column_map_eq_self Y fun i h hh => hev _ fun hm => by
          linarith [hm.2, hh.1])
    · have h2 := hfix _ (hfix' (g x) hx)
      show x.2 ∉ Ioo ζ (1 - ζ)
      rw [← hg.injective h2]
      exact hx
    · rw [mem_preimage, hfix x (hfix' x hx)]
      exact hx

variable {T : SkeinDiagram X Y}
  {loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (S × ℝ)}
  {coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → S × ℝ}

omit [FiniteDimensional ℝ E] in
/-- The images of the members of a family of diagrams, run on another schedule, under the members of
a family of maps which are the identity near the faces form a family of diagrams. -/
theorem isDiagramFamily_moved (hf : IsDiagramFamily T loop edge coupon) {G : ℝ → S × ℝ → S × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞ fun p : ℝ × (S × ℝ) => G p.1 p.2)
    (hGf : ∀ s, FixesFaces I (G s)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    IsDiagramFamily T
      (fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G p.1) (loop i (θ p.1, p.2)))
      (fun i p => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G p.1) (edge i (θ p.1, p.2)))
      fun c p => G p.1 (coupon c (θ p.1, p.2)) := by
  have hF := Canon.contMDiff_tangentMap_family hG
  have hr : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F],
      ContDiff ℝ ∞ fun p : ℝ × F => (θ p.1, p.2) := fun {F} _ _ =>
    (hθ.comp contDiff_fst).prodMk contDiff_snd
  refine ⟨fun i => ?_, fun i => ?_, fun c => ?_, fun s => ⟨movedBy (hf.member (θ s)) (hGf s), ?_⟩⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk ((hf.smooth_loop i).comp hr.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((hf.smooth_edge i).comp hr.contMDiff.contMDiffOn fun p hp => ⟨mem_univ _, hp.2⟩))
  · exact hG.comp (contDiff_fst.contMDiff.prodMk ((hf.smooth_coupon c).comp hr.contMDiff))
  · exact ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

omit [FiniteDimensional ℝ E] in
/-- A diagram with the pieces of another is reached from it in one step of isotopy. -/
theorem isotopyStep_of_hasPieces {T' : SkeinDiagram X Y}
    (h : T'.graph.HasPieces T.graph T.graph.loop T.graph.edge T.graph.coupon) : T.IsotopyStep T' :=
  ⟨fun i p => T.graph.loop i p.2, fun i p => T.graph.edge i p.2, fun c p => T.graph.coupon c p.2,
    fun i => (T.graph.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff,
    fun i => (T.graph.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun _ hp => hp.2,
    fun c => (T.graph.smooth_coupon c).comp contDiff_snd.contMDiff,
    fun _ => ⟨T, Canon.EmbeddedRibbonGraph.hasPieces_self _⟩,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl, h⟩

omit [FiniteDimensional ℝ E] in
/-- A diagram is reached from its image under the identity in one step of isotopy. -/
theorem isotopyStep_movedBy_id (T : SkeinDiagram X Y) {g : S × ℝ → S × ℝ} (hg : FixesFaces I g)
    (hid : ∀ x, g x = x) : T.IsotopyStep (movedBy T hg) := by
  obtain rfl : g = fun x => x := funext hid
  refine isotopyStep_of_hasPieces ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl,
    fun _ => rfl, fun _ => rfl, fun i t => ?_, fun i t _ => ?_, fun _ _ _ => rfl⟩
  · exact congrFun (tangentMap_id (I := I.prod 𝓘(ℝ)) (M := S × ℝ)) (T.graph.loop i t)
  · exact congrFun (tangentMap_id (I := I.prod 𝓘(ℝ)) (M := S × ℝ)) (T.graph.edge i t)

omit [FiniteDimensional ℝ E] in
/-- A step of isotopy, with motions which fix the faces at both ends, is a step of isotopy between
the moved diagrams. -/
theorem isotopyStep_movedBy {T' : SkeinDiagram X Y} (h : T.IsotopyStep T')
    {G G' : ℝ → S × ℝ → S × ℝ}
    (hG : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞ fun p : ℝ × (S × ℝ) => G p.1 p.2)
    (hG' : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞ fun p : ℝ × (S × ℝ) => G' p.1 p.2)
    (hG0 : ∀ x, G 0 x = x) (hG0' : ∀ x, G' 0 x = x) (hf : ∀ s, FixesFaces I (G s))
    (hf' : ∀ s, FixesFaces I (G' s)) : (movedBy T (hf 1)).IsotopyStep (movedBy T' (hf' 1)) := by
  obtain ⟨loop, edge, coupon, hF, hl, he, hc, h1⟩ := h.exists_family
  have hK : ContMDiff (𝓘(ℝ).prod (I.prod 𝓘(ℝ))) (I.prod 𝓘(ℝ)) ∞
      fun p : ℝ × (S × ℝ) => G (1 - p.1) (G' p.1 p.2) :=
    hG.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk hG')
  have hK0 : (fun x => G (1 - 0) (G' 0 x)) = G 1 := funext fun x => by rw [hG0', sub_zero]
  have hK1 : (fun x => G (1 - 1) (G' 1 x)) = G' 1 := funext fun x => by rw [sub_self, hG0]
  have hm := isDiagramFamily_moved hF hK (fun s => (hf (1 - s)).comp (hf' s)) contDiff_id
  refine ⟨_, _, _, hm.smooth_loop, hm.smooth_edge, hm.smooth_coupon, hm.exists_diagram,
    fun i t => ?_, fun i t ht => ?_, fun c p hp => ?_, ?_⟩
  · exact (congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (loop i (0, t))) hK0).trans
      (congrArg (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G 1)) (hl i t))
  · exact (congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (edge i (0, t))) hK0).trans
      (congrArg (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G 1)) (he i t ht))
  · exact (congrFun hK0 (coupon c (0, p))).trans (congrArg (G 1) (hc c p hp))
  · obtain ⟨eL, eE, eC, kL, kE, kC, hL, hE, hC⟩ := h1
    exact ⟨eL, eE, eC, kL, kE, kC,
      fun i t => (congrArg (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G' 1)) (hL i t)).trans
        (congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (loop i (1, t))) hK1).symm,
      fun i t ht => (congrArg (tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) (G' 1)) (hE i t ht)).trans
        (congrArg (fun g => tangentMap (I.prod 𝓘(ℝ)) (I.prod 𝓘(ℝ)) g (edge i (1, t))) hK1).symm,
      fun c p hp => (congrArg (G' 1) (hC c p hp)).trans (congrFun hK1 (coupon c (1, p))).symm⟩

end Motion

variable {M : Type w} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] {V : Type u} [Category.{v} V] [MonoidalCategory V]
  [RightRigidCategory V] {X Y : SkeinObject V 𝓘(ℝ, ℝ × ℝ) M}

/-- The height of every coupon of the diagram grows in its second parameter. -/
def IsUpright (T : SkeinDiagram X Y) : Prop :=
  ∀ c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (T.graph.coupon c p).2) q (0, 1)

/-- One step of isotopy from `T` to `T'` through diagrams whose coupons are upward. -/
def UprightStep (T T' : SkeinDiagram X Y) : Prop :=
  ∃ (loop : Fin T.graph.numLoops → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))
    (edge : Fin T.graph.numEdges → ℝ × ℝ → TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ))
    (coupon : Fin T.graph.numCoupons → ℝ × (ℝ × ℝ) → M × ℝ),
    IsDiagramFamily T loop edge coupon ∧
      (∀ s c, ∀ q ∈ unitSquare, 0 < fderiv ℝ (fun p => (coupon c (s, p)).2) q (0, 1)) ∧
      (∀ i t, loop i (0, t) = T.graph.loop i t) ∧
      (∀ i, ∀ t ∈ Icc (0 : ℝ) 1, edge i (0, t) = T.graph.edge i t) ∧
      (∀ c, ∀ p ∈ Icc (0 : ℝ × ℝ) 1, coupon c (0, p) = T.graph.coupon c p) ∧
      T'.graph.HasPieces T.graph (fun i t => loop i (1, t)) (fun i t => edge i (1, t))
        fun c p => coupon c (1, p)

variable [T2Space M] [SigmaCompactSpace M]

/-- A diagram is moved to one with upward coupons by a motion which fixes the faces. -/
theorem exists_isUpright_movedBy (T : SkeinDiagram X Y) :
    ∃ G : ℝ → M × ℝ → M × ℝ,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
        (fun p : ℝ × M × ℝ => G p.1 p.2) ∧ (∀ x, G 0 x = x) ∧
      ∃ hG : ∀ s, FixesFaces 𝓘(ℝ, ℝ × ℝ) (G s), IsUpright (movedBy T (hG 1)) := by
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := Icc_prod_Icc _ _ _ _
  obtain ⟨G, η, hη, hG, hGinj, hGimm, hGfix, hG0, hGup⟩ :=
    exists_upright_placement T.graph.smooth_coupon
      (fun c q hq => T.graph.immersed_coupon c q (hsq ▸ hq))
      (fun c c' q hq q' hq' h => Prod.mk.inj (T.graph.injOn_coupon
        (x₁ := (c, q)) (x₂ := (c', q')) (hsq ▸ hq : q ∈ Icc (0 : ℝ × ℝ) 1)
        (hsq ▸ hq' : q' ∈ Icc (0 : ℝ × ℝ) 1) h))
      (fun c q hq => by
        obtain ⟨ζ, hζ⟩ := T.collar
        have h2 := Canon.SkeinDiagram.IsCollarWidth.coupon_mem hζ c
          (hsq ▸ hq : q ∈ Icc (0 : ℝ × ℝ) 1)
        exact ⟨hζ.1.trans h2.1, by linarith [h2.2, hζ.1]⟩)
  exact ⟨G, hG, hG0, fun s =>
    ⟨hG.comp (contMDiff_const.prodMk contMDiff_id), hGinj s, hGimm s, η, hη, hGfix s⟩, hGup⟩

/-- Every diagram is isotopic to one with upward coupons. -/
theorem exists_isIsotopic_isUpright (T : SkeinDiagram X Y) :
    ∃ T' : SkeinDiagram X Y, T.IsIsotopic T' ∧ IsUpright T' := by
  obtain ⟨G, hG, hG0, hf, hup⟩ := exists_isUpright_movedBy T
  refine ⟨movedBy T (hf 1), .trans _ (movedBy T (hf 0)) _
    (.rel _ _ (isotopyStep_movedBy_id T (hf 0) hG0)) (.rel _ _ ?_), hup⟩
  exact isotopyStep_movedBy (isotopyStep_of_hasPieces (Canon.EmbeddedRibbonGraph.hasPieces_self _))
    (G := fun _ => G 0) (G' := G)
    (hG.comp (contMDiff_const.prodMk contMDiff_snd)) hG hG0 hG0 (fun _ => hf 0) hf

variable [IsOrientedAtlas M]

/-- **A step of isotopy between diagrams with upward coupons can be made through such diagrams.** -/
theorem uprightStep_of_isotopyStep {T T' : SkeinDiagram X Y} (h : T.IsotopyStep T')
    (hT : IsUpright T) (hT' : IsUpright T') : UprightStep T T' := by
  obtain ⟨loop, edge, coupon, hf, hl, he, hc, h1⟩ := h.exists_family
  have hsq : unitSquare = Icc (0 : ℝ × ℝ) 1 := Icc_prod_Icc _ _ _ _
  have hd : ∀ s c q, DifferentiableAt ℝ (fun p => (coupon c (s, p)).2) q := fun s c q =>
    (((hf.smooth_coupon c).comp (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt
      (by simp)).snd.differentiableAt
  have hd' : ∀ (U : SkeinDiagram X Y) c q, DifferentiableAt ℝ (fun p => (U.graph.coupon c p).2) q :=
    fun U c q => ((U.graph.smooth_coupon c).mdifferentiableAt (by simp)).snd.differentiableAt
  obtain ⟨θ, G, η, hθ, hθ0, hθ1, hη, hG, hGinj, hGimm, hGfix, hGend, hGup⟩ :=
    exists_upright_motion hf.smooth_coupon
      (fun s _ c q hq => (hf.member s).graph.immersed_coupon c q (hsq ▸ hq))
      (fun s _ c c' q hq q' hq' h => Prod.mk.inj ((hf.member s).graph.injOn_coupon
        (x₁ := (c, q)) (x₂ := (c', q')) (hsq ▸ hq : q ∈ Icc (0 : ℝ × ℝ) 1)
        (hsq ▸ hq' : q' ∈ Icc (0 : ℝ × ℝ) 1) h))
      (fun s _ c q hq => by
        obtain ⟨ζ, hζ⟩ := (hf.member s).collar
        have h2 : (coupon c (s, q)).2 ∈ Ioo ζ (1 - ζ) :=
          Canon.SkeinDiagram.IsCollarWidth.coupon_mem hζ c (hsq ▸ hq : q ∈ Icc (0 : ℝ × ℝ) 1)
        exact ⟨hζ.1.trans h2.1, by linarith [h2.2, hζ.1]⟩)
      (fun c q hq => by
        rw [fderiv_eq_of_eqOn_square (hd 0 c q) (hd' T c q)
          (fun p hp => congrArg Prod.snd (hc c p (hsq ▸ hp))) hq]
        exact hT c q hq)
      (fun c q hq => by
        obtain ⟨eL, eE, eC, -, -, -, -, -, hC⟩ := h1
        rw [fderiv_eq_of_eqOn_square (hd 1 c q) (hd' T' (eC c) q)
          (fun p hp => congrArg Prod.snd (hC c p (hsq ▸ hp)).symm) hq]
        exact hT' (eC c) q hq)
  have hGf : ∀ s, FixesFaces 𝓘(ℝ, ℝ × ℝ) (G s) := fun s =>
    ⟨hG.comp (contMDiff_const.prodMk contMDiff_id), hGinj s, hGimm s, η, hη, hGfix s⟩
  have hid : ∀ s, s ≤ 0 ∨ 1 ≤ s → ∀ b : TangentBundle (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (M × ℝ),
      tangentMap (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)) (G s) b = b := fun s hs b => by
    rw [show G s = id from funext (hGend s hs), tangentMap_id]
    rfl
  refine ⟨_, _, _, isDiagramFamily_moved hf hG hGf hθ, hGup, fun i t => ?_, fun i t ht => ?_,
    fun c p hp => ?_, ?_⟩
  · exact (hid 0 (.inl le_rfl) _).trans (by rw [hθ0 0 le_rfl]; exact hl i t)
  · exact (hid 0 (.inl le_rfl) _).trans (by rw [hθ0 0 le_rfl]; exact he i t ht)
  · exact (hGend 0 (.inl le_rfl) _).trans (by rw [hθ0 0 le_rfl]; exact hc c p hp)
  · exact h1.congr (fun i t => ((hid 1 (.inr le_rfl) _).trans (by rw [hθ1 1 le_rfl])).symm)
      (fun i t _ => ((hid 1 (.inr le_rfl) _).trans (by rw [hθ1 1 le_rfl])).symm)
      fun c p _ => ((hGend 1 (.inr le_rfl) _).trans (by rw [hθ1 1 le_rfl])).symm

/-- **Isotopies between diagrams with upward coupons go through such diagrams.** -/
theorem isIsotopic_iff_uprightStep {T T' : SkeinDiagram X Y} (hT : IsUpright T)
    (hT' : IsUpright T') : T.IsIsotopic T' ↔ Relation.EqvGen UprightStep T T' := by
  refine ⟨fun h => ?_, fun h => h.mono fun A B hAB => ?_⟩
  · suffices key : ∀ {A B : SkeinDiagram X Y}, A.IsIsotopic B → ∀ {G G' : ℝ → M × ℝ → M × ℝ},
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × M × ℝ => G p.1 p.2) →
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞
          (fun p : ℝ × M × ℝ => G' p.1 p.2) → (∀ x, G 0 x = x) → (∀ x, G' 0 x = x) →
        ∀ (hf : ∀ s, FixesFaces 𝓘(ℝ, ℝ × ℝ) (G s)) (hf' : ∀ s, FixesFaces 𝓘(ℝ, ℝ × ℝ) (G' s)),
        IsUpright (movedBy A (hf 1)) → IsUpright (movedBy B (hf' 1)) →
          Relation.EqvGen UprightStep (movedBy A (hf 1)) (movedBy B (hf' 1)) by
      have hs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)))
          (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) ∞ (fun p : ℝ × M × ℝ => p.2) := contMDiff_snd
      have hU : ∀ {U : SkeinDiagram X Y}, IsUpright U →
          IsUpright (movedBy U (FixesFaces.id (I := 𝓘(ℝ, ℝ × ℝ)))) := fun hU => hU
      have h1 := key h hs hs (fun _ => rfl) (fun _ => rfl) (fun _ => .id) (fun _ => .id) (hU hT)
        (hU hT')
      exact .trans _ _ _ (.rel _ _ (uprightStep_of_isotopyStep
        (isotopyStep_movedBy_id T .id fun _ => rfl) hT (hU hT))) (.trans _ _ _ h1 (.symm _ _
          (.rel _ _ (uprightStep_of_isotopyStep (isotopyStep_movedBy_id T' .id fun _ => rfl) hT'
            (hU hT')))))
    intro A B hAB
    induction hAB with
    | rel A B hAB =>
      intro G G' hG hG' hG0 hG0' hf hf' hA hB
      exact .rel _ _ (uprightStep_of_isotopyStep (isotopyStep_movedBy hAB hG hG' hG0 hG0' hf hf')
        hA hB)
    | refl A =>
      intro G G' hG hG' hG0 hG0' hf hf' hA hB
      exact .rel _ _ (uprightStep_of_isotopyStep (isotopyStep_movedBy (isotopyStep_of_hasPieces
        (Canon.EmbeddedRibbonGraph.hasPieces_self _)) hG hG' hG0 hG0' hf hf') hA hB)
    | symm A B _ ih =>
      intro G G' hG hG' hG0 hG0' hf hf' hA hB
      exact .symm _ _ (ih hG' hG hG0' hG0 hf' hf hB hA)
    | trans A B C _ _ ih ih' =>
      intro G G' hG hG' hG0 hG0' hf hf' hA hC
      obtain ⟨K, hK, hK0, hk, hB⟩ := exists_isUpright_movedBy B
      exact .trans _ _ _ (ih hG hK hG0 hK0 hf hk hA hB) (ih' hK hG' hK0 hG0' hk hf' hB hC)
  · obtain ⟨l, e, c, hf, -, h⟩ := hAB
    exact ⟨l, e, c, hf.smooth_loop, hf.smooth_edge, hf.smooth_coupon, hf.exists_diagram, h⟩

end Published2.Links.SkeinCategory
