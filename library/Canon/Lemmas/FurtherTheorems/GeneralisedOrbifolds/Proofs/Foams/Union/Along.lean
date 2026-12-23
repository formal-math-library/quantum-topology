/-
Ribbon graphs along the dual of a disjoint union.
-/
import Canon.Lemmas.DGGPR.Operations.Union
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Moves
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Union.Pictured

/-!
# Ribbon graphs along the dual of a disjoint union

Two ribbon graphs along the duals of the parts of a triangulated disjoint union, drawn side by side,
lie along the dual of the whole.

## Main definitions

* `FurtherTheorems.GeneralisedOrbifolds.IsDrawnPart`: a part of a drawn ribbon graph.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.isDrawnPart_juxtapose_left`,
  `FurtherTheorems.GeneralisedOrbifolds.isDrawnPart_juxtapose_right`: the parts of a juxtaposition.
* `FurtherTheorems.GeneralisedOrbifolds.isAlongDual_juxtapose`.
-/

open CategoryTheory DefectTQFT DefectTQFT.SpecialOrbifoldDatum DGGPR FurtherTheory.Orbifold Function
  MonoidalCategory FurtherNotions.DualGraph RibbonGraphB Set
open FieldTheoryResults.Orbifold (IsPart)
open scoped ContDiff Manifold Topology

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds

/-- The derivative of a function read through a block is its derivative at the image. -/
private theorem fderiv_tube_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {m : Block}
    (hm : m.det ≠ 0) {l l' : ℝ × ℝ × ℝ → F} {w : ℝ × ℝ × ℝ}
    (h : (l' ∘ Block.tube fun _ => m) =ᶠ[𝓝 w] l) (v : ℝ × ℝ × ℝ) :
    fderiv ℝ l' (Block.tube (fun _ => m) w) (m.linTube v) = fderiv ℝ l w v := by
  have hi := Block.tube_inv_tube (P := fun _ => m) (fun _ => hm)
  have hd : DifferentiableAt ℝ l' (Block.tube (fun _ => m) w) ↔
      DifferentiableAt ℝ (l' ∘ Block.tube fun _ => m) w := by
    refine ⟨fun h => h.comp w (Block.hasFDerivAt_tube_const m w).differentiableAt, fun h => ?_⟩
    refine (((hi w).symm ▸ h).comp _ (Block.hasFDerivAt_tube_const m.inv
      (Block.tube (fun _ => m) w)).differentiableAt).congr_of_eventuallyEq (.of_forall fun p => ?_)
    exact congrArg l' (Block.tube_tube_inv (P := fun _ => m) (fun _ => hm) p).symm
  rw [← h.fderiv_eq]
  by_cases hl : DifferentiableAt ℝ l' (Block.tube (fun _ => m) w)
  · rw [fderiv_comp w hl (Block.hasFDerivAt_tube_const m w).differentiableAt,
      ContinuousLinearMap.comp_apply, Block.fderiv_tube_const]
  · simp [fderiv_zero_of_not_differentiableAt hl,
      fderiv_zero_of_not_differentiableAt (mt hd.2 hl)]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {R R' R₁ R₁' : DecoratedSurface C} {W : BordismB R.surface R'.surface}
  {W₁ : BordismB R₁.surface R₁'.surface}

/-- The graph `G₁`, shrunk by the block `m` and carried by `f`, is the part of `G` with the ribbons
`ι` and the coupons `κ`. -/
structure IsDrawnPart (G₁ : CobordismGraph (S := R₁) (S' := R₁') W₁)
    (G : CobordismGraph (S := R) (S' := R') W) (f : W₁.carrier → W.carrier) (m : Block)
    (ι : Fin G₁.diagram.graph.ribbons → Fin G.diagram.graph.ribbons)
    (κ : Fin G₁.diagram.graph.coupons → Fin G.diagram.graph.coupons) : Prop where
  /-- The block is invertible. -/
  det_ne : m.det ≠ 0
  /-- The block keeps the square. -/
  app_mem : ∀ p ∈ openSquare, m.app p ∈ openSquare
  /-- The ribbons are the shrunk ribbons. -/
  strand : ∀ ρ, G.diagram.strand (ι ρ) = fun u => Block.tube (fun _ => m) (G₁.diagram.strand ρ u)
  /-- The framings are the shrunk framings. -/
  framing : ∀ ρ, G.diagram.framing (ι ρ) = fun u => m.linTube (G₁.diagram.framing ρ u)
  /-- The coupons are the shrunk coupons. -/
  plaque : ∀ c, G.diagram.plaque (κ c) = fun q => Block.tube (fun _ => m) (G₁.diagram.plaque c q)
  /-- The colours of the ribbons are kept. -/
  ribbon : ∀ ρ, G.diagram.colouring.ribbon (ι ρ) = G₁.diagram.colouring.ribbon ρ
  /-- The colours of the coupons are kept. -/
  coupon : ∀ c, Arrow.mk (G.diagram.colouring.coupon (κ c)) =
    Arrow.mk (G₁.diagram.colouring.coupon c)
  /-- The directions are kept. -/
  dir : ∀ ρ, G.diagram.graph.dir (ι ρ) = G₁.diagram.graph.dir ρ
  /-- The legs are kept. -/
  legs : ∀ c top, G.diagram.graph.legs (κ c) top =
    (G₁.diagram.graph.legs c top).map fun b => (ι b.1, b.2)
  /-- The embedding is that of the whole. -/
  chart : ∀ w ∈ G₁.nhd, (w.1, w.2.1) ∈ openSquare → Block.tube (fun _ => m) w ∈ G.nhd ∧
    ∀ h h₁, G.chart h (Block.tube (fun _ => m) w) = f (G₁.chart h₁ w)

section Juxtapose

variable {R₂ R₂' : DecoratedSurface C} {W₂ : BordismB R₂.surface R₂'.surface}
  (G₁ : CobordismGraph (S := R₁) (S' := R₁') W₁) (G₂ : CobordismGraph (S := R₂) (S' := R₂') W₂)

/-- The size of the strip between two graphs that are drawn side by side. -/
theorem gap_mem : (1 / 8 : ℝ) ∈ Ioc (0 : ℝ) (1 / 8) := ⟨by norm_num, le_rfl⟩

/-- The first graph is a part of the juxtaposition. -/
theorem isDrawnPart_juxtapose_left :
    IsDrawnPart G₁ (G₁.juxtapose G₂ gap_mem) Sum.inl (Block.shrinkLow (1 / 8))
      (Fin.castAdd G₂.diagram.graph.ribbons) (Fin.castAdd G₂.diagram.graph.coupons) where
  det_ne := (Block.det_shrinkLow_pos gap_mem).ne'
  app_mem := Block.shrinkLow_mem_openSquare gap_mem
  strand ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  framing ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  plaque c := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  ribbon ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy, Colouring.sum]
  coupon c := Colouring.sum_coupon_castAdd _ _ c
  dir ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  legs c top := RibbonGraphB.sum_legs_castAdd _ _ c top
  chart w hw hsq := ⟨Or.inl (G₁.tube_mem_lowNhd gap_mem hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare gap_mem hsq).1),
    fun hn h₁ => G₁.chart_juxtapose_tube_low G₂ gap_mem hn h₁ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare gap_mem hsq).1⟩

/-- The second graph is a part of the juxtaposition. -/
theorem isDrawnPart_juxtapose_right :
    IsDrawnPart G₂ (G₁.juxtapose G₂ gap_mem) Sum.inr (Block.shrinkHigh (1 / 8))
      (Fin.natAdd G₁.diagram.graph.ribbons) (Fin.natAdd G₁.diagram.graph.coupons) where
  det_ne := (Block.det_shrinkHigh_pos gap_mem).ne'
  app_mem := Block.shrinkHigh_mem_openSquare gap_mem
  strand ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  framing ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  plaque c := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  ribbon ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy, Colouring.sum]
  coupon c := Colouring.sum_coupon_natAdd _ _ c
  dir ρ := by simp [CobordismGraph.juxtapose, Diagram.union, Diagram.moveBy]
  legs c top := RibbonGraphB.sum_legs_natAdd _ _ c top
  chart w hw hsq := ⟨Or.inr (G₂.tube_mem_highNhd gap_mem hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare gap_mem hsq).2),
    fun hn h₂ => G₁.chart_juxtapose_tube_high G₂ gap_mem hn h₂ hw
      (CGP.CobordismGraph.mul_lt_of_mem_openSquare gap_mem hsq).2⟩

end Juxtapose

section Part

variable {τ : OrderedTriangulation R.surface} {τ' : OrderedTriangulation R'.surface}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₁' : OrderedTriangulation R₁'.surface}
  {t : BordismTriangulation W τ τ'} {t₁ : BordismTriangulation W₁ τ₁ τ₁'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {f : W₁.carrier → W.carrier} {G₁ : CobordismGraph (S := R₁) (S' := R₁') W₁}
  {G : CobordismGraph (S := R) (S' := R') W} {m : Block}
  {ι : Fin G₁.diagram.graph.ribbons → Fin G.diagram.graph.ribbons}
  {κ : Fin G₁.diagram.graph.coupons → Fin G.diagram.graph.coupons}
  (hP : IsPart t₁ t α f) (hG : IsDrawnPart G₁ G f m ι κ)

/-- The coordinates at a tetrahedron of the points of a drawing. -/
private def drawnCoord (t : BordismTriangulation W τ τ') (G : CobordismGraph (S := R) (S' := R') W)
    (h : G.nhd.Nonempty) (s : t.toTriangulation.Simplex 3) (p : ℝ × ℝ × ℝ) (j : Fin 4) : ℝ :=
  coordinates t.toTriangulation (G.chart h p) (s.vertex j)

include hP hG in
private theorem drawnCoord_tube (h : G.nhd.Nonempty) (h₁ : G₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ G₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare) (s : t₁.toTriangulation.Simplex 3) :
    drawnCoord t G h (hP.mapSimplex s) (Block.tube (fun _ => m) w) = drawnCoord t₁ G₁ h₁ s w := by
  funext j
  rw [drawnCoord, drawnCoord, (hG.chart w hw hsq).2 h h₁, hP.vertex_mapSimplex,
    hP.coordinates_apply_vertex]

include hP hG in
private theorem fderiv_drawnCoord_tube (h : G.nhd.Nonempty) (h₁ : G₁.nhd.Nonempty) {w : ℝ × ℝ × ℝ}
    (hw : w ∈ G₁.nhd) (hsq : (w.1, w.2.1) ∈ openSquare) (s : t₁.toTriangulation.Simplex 3)
    (v : ℝ × ℝ × ℝ) :
    fderiv ℝ (drawnCoord t G h (hP.mapSimplex s)) (Block.tube (fun _ => m) w) (m.linTube v) =
      fderiv ℝ (drawnCoord t₁ G₁ h₁ s) w v := by
  refine fderiv_tube_apply hG.det_ne ?_ v
  have ho : IsOpen {x : ℝ × ℝ × ℝ | (x.1, x.2.1) ∈ openSquare} :=
    (isOpen_Ioo.prod isOpen_Ioo).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  filter_upwards [(G₁.isOpen_nhd.inter ho).mem_nhds ⟨hw, hsq⟩] with x hx
  exact drawnCoord_tube hP hG h h₁ hx.1 hx.2 s

variable {line₁ : Fin G₁.diagram.graph.ribbons → t₁.toTriangulation.Simplex 2}
  {point₁ : Fin G₁.diagram.graph.coupons → t₁.toTriangulation.Simplex 3}
  {line : Fin G.diagram.graph.ribbons → t.toTriangulation.Simplex 2}
  {point : Fin G.diagram.graph.coupons → t.toTriangulation.Simplex 3} {r : ℝ}
  (h₁ : IsPictured t₁ G₁ line₁ point₁ r) (hl : ∀ ρ, line (ι ρ) = hP.mapSimplex (line₁ ρ))
  (hp : ∀ c, point (κ c) = hP.mapSimplex (point₁ c))

include hG h₁ hl hp in
open scoped Classical in
private theorem legs_part (hr : ∀ F, hP.mapSimplex F ∈ range line ↔ F ∈ range line₁)
    (c : Fin G₁.diagram.graph.coupons) (top : Bool) :
    (G.diagram.graph.legs (κ c) top).map (fun b => line b.1) =
        ((legFaces (t.sign (point (κ c))) top).map (point (κ c)).face).filter (· ∈ range line) ∧
      ∀ b ∈ G.diagram.graph.legs (κ c) top, G.diagram.graph.upward b (!top) = true := by
  obtain ⟨h2, h3⟩ := h₁.legs c top
  constructor
  · have hface : (hP.mapSimplex (point₁ c)).face = hP.mapSimplex ∘ (point₁ c).face :=
      funext fun i => hP.face_mapSimplex _ i
    have hlegs : (G.diagram.graph.legs (κ c) top).map (fun b => line b.1) =
        ((G₁.diagram.graph.legs c top).map fun b => line₁ b.1).map hP.mapSimplex := by
      rw [hG.legs, List.map_map, List.map_map]
      exact List.map_congr_left fun b _ => hl b.1
    rw [hlegs, h2, hp, hP.sign_eq _ (hP.mapSimplex (point₁ c)) rfl, hface, ← List.map_map,
      List.filter_map (f := hP.mapSimplex)]
    exact congrArg (List.map hP.mapSimplex) (List.filter_congr fun F _ =>
      decide_eq_decide.2 (hr F).symm)
  · intro b hb
    rw [hG.legs] at hb
    obtain ⟨b₀, hb₀, rfl⟩ := List.mem_map.1 hb
    have h := h3 b₀ hb₀
    unfold RibbonGraphB.upward at h ⊢
    rw [hG.dir]
    exact h

include hG h₁ hp in
private theorem coupon_part (h : G.nhd.Nonempty) (c : Fin G₁.diagram.graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) :
    G.chart h (G.diagram.plaque (κ c) q) ∈ t.toTriangulation.simplex (point (κ c)).1 ∧
      inCube (t.sign (point (κ c))) (drawnCoord t G h (point (κ c)) (G.diagram.plaque (κ c) q)) =
        (2 * r * (2 * q.1 - 1), r * (2 * q.2 - 1), 0) := by
  have hc := G₁.diagram.plaque_mem_openCube c q hq
  have hw := G₁.support_subset_nhd ⟨G₁.diagram.plaque_mem_support c hq, hc⟩
  obtain ⟨h2, h3⟩ := h₁.coupon ⟨_, hw⟩ c q hq
  rw [hG.plaque, hp, hP.sign_eq _ (hP.mapSimplex (point₁ c)) rfl,
    drawnCoord_tube hP hG h ⟨_, hw⟩ hw hc.1, (hG.chart _ hw hc.1).2 h ⟨_, hw⟩]
  exact ⟨(hP.mem_simplex_iff _ _).2 h2, h3⟩

include hG h₁ hl in
private theorem strand_part (h : G.nhd.Nonempty) (ρ : Fin G₁.diagram.graph.ribbons) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hcube : G.diagram.strand (ι ρ) u ∈ openCube) :
    ∃ (s : t.toTriangulation.Simplex 3) (i : Fin 4), s.face i = line (ι ρ) ∧
      G.chart h (G.diagram.strand (ι ρ) u) ∈ t.toTriangulation.simplex s.1 ∧
      (∃ d ∈ Icc (2 * r) 1, inCube (t.sign s) (drawnCoord t G h s (G.diagram.strand (ι ρ) u)) =
        legCurve r (-inCube (t.sign s) (Pi.single i 1)) d) ∧
      ((∀ j, 0 < drawnCoord t G h s (G.diagram.strand (ι ρ) u) j) →
        IsInFront i (fderiv ℝ (drawnCoord t G h s) (G.diagram.strand (ι ρ) u)
          (deriv (G.diagram.strand (ι ρ)) u)) (fderiv ℝ (drawnCoord t G h s)
            (G.diagram.strand (ι ρ) u) (G.diagram.framing (ι ρ) u))) := by
  have hs := G₁.diagram.strand_mem_support ρ hu
  rw [hG.strand] at hcube
  have hc : G₁.diagram.strand ρ u ∈ openCube :=
    ⟨G₁.diagram.fst_mem_openSquare_of_mem_support hs, hcube.2⟩
  have hw := G₁.support_subset_nhd ⟨hs, hc⟩
  obtain ⟨s, i, hi, h2, h3, h4⟩ := h₁.strand ⟨_, hw⟩ ρ u hu hc
  refine ⟨hP.mapSimplex s, i, ?_, ?_, ?_, ?_⟩
  · rw [hP.face_mapSimplex, hi, hl]
  · rw [hG.strand, (hG.chart _ hw hc.1).2 h ⟨_, hw⟩]
    exact (hP.mem_simplex_iff _ _).2 h2
  · rw [hG.strand, hP.sign_eq _ (hP.mapSimplex s) rfl, drawnCoord_tube hP hG h ⟨_, hw⟩ hw hc.1]
    exact h3
  · have hd : deriv (G.diagram.strand (ι ρ)) u = m.linTube (deriv (G₁.diagram.strand ρ) u) := by
      rw [hG.strand]
      exact Block.deriv_tube_const_comp m
        (((G₁.diagram.strand_contDiff ρ).differentiable (by simp)).differentiableAt)
    have hk := fderiv_drawnCoord_tube hP hG h ⟨_, hw⟩ hw hc.1 s
    rw [hd, hG.strand, hG.framing, drawnCoord_tube hP hG h ⟨_, hw⟩ hw hc.1, hk, hk]
    exact h4

end Part

section Union

variable {R₂ R₂' : DecoratedSurface C} {W₂ : BordismB R₂.surface R₂'.surface}
  {τ₁ : OrderedTriangulation R₁.surface} {τ₁' : OrderedTriangulation R₁'.surface}
  {τ₂ : OrderedTriangulation R₂.surface} {τ₂' : OrderedTriangulation R₂'.surface}
  {τ : OrderedTriangulation (R₁.sum R₂).surface} {τ' : OrderedTriangulation (R₁'.sum R₂').surface}
  {t₁ : BordismTriangulation W₁ τ₁ τ₁'} {t₂ : BordismTriangulation W₂ τ₂ τ₂'}
  {t : BordismTriangulation (W₁.sum W₂) τ τ'}
  {α : Fin t₁.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  {β : Fin t₂.toTriangulation.numVertices → Fin t.toTriangulation.numVertices}
  (hP₁ : IsPart t₁ t α Sum.inl) (hP₂ : IsPart t₂ t β Sum.inr) (hv : Bijective (Sum.elim α β))
  {G₁ : CobordismGraph (S := R₁) (S' := R₁') W₁} {G₂ : CobordismGraph (S := R₂) (S' := R₂') W₂}
  {line₁ : Fin G₁.diagram.graph.ribbons → t₁.toTriangulation.Simplex 2}
  {point₁ : Fin G₁.diagram.graph.coupons → t₁.toTriangulation.Simplex 3}
  {line₂ : Fin G₂.diagram.graph.ribbons → t₂.toTriangulation.Simplex 2}
  {point₂ : Fin G₂.diagram.graph.coupons → t₂.toTriangulation.Simplex 3}
  {line : Fin (G₁.diagram.graph.ribbons + G₂.diagram.graph.ribbons) → t.toTriangulation.Simplex 2}
  {point : Fin (G₁.diagram.graph.coupons + G₂.diagram.graph.coupons) →
    t.toTriangulation.Simplex 3}
  (hl₁ : ∀ ρ, line (Fin.castAdd _ ρ) = hP₁.mapSimplex (line₁ ρ))
  (hl₂ : ∀ ρ, line (Fin.natAdd _ ρ) = hP₂.mapSimplex (line₂ ρ))
  (hp₁ : ∀ c, point (Fin.castAdd _ c) = hP₁.mapSimplex (point₁ c))
  (hp₂ : ∀ c, point (Fin.natAdd _ c) = hP₂.mapSimplex (point₂ c))

include hv hl₁ hl₂ hp₁ hp₂ in
private theorem isPictured_juxtapose {r : ℝ} (h₁ : IsPictured t₁ G₁ line₁ point₁ r)
    (h₂ : IsPictured t₂ G₂ line₂ point₂ r) :
    IsPictured (R := R₁.sum R₂) (R' := R₁'.sum R₂') t (G₁.juxtapose G₂ gap_mem) line point r := by
  have hne (F F') : hP₁.mapSimplex F ≠ hP₂.mapSimplex F' := fun e =>
    Sum.inl_ne_inr ((bijective_mapSimplex hP₁ hP₂ hv 2).1 (a₁ := .inl F) (a₂ := .inr F') e)
  have hr₁ (F) : hP₁.mapSimplex F ∈ range line ↔ F ∈ range line₁ := by
    refine ⟨fun ⟨ρ, e⟩ => ?_, fun ⟨ρ, e⟩ => ⟨Fin.castAdd _ ρ, e ▸ hl₁ ρ⟩⟩
    induction ρ using Fin.addCases with
    | left ρ => exact ⟨ρ, hP₁.mapSimplex_injective ((hl₁ ρ).symm.trans e)⟩
    | right ρ => exact absurd (e.symm.trans (hl₂ ρ)) (hne _ _)
  have hr₂ (F) : hP₂.mapSimplex F ∈ range line ↔ F ∈ range line₂ := by
    refine ⟨fun ⟨ρ, e⟩ => ?_, fun ⟨ρ, e⟩ => ⟨Fin.natAdd _ ρ, e ▸ hl₂ ρ⟩⟩
    induction ρ using Fin.addCases with
    | left ρ => exact absurd ((hl₁ ρ).symm.trans e) (hne _ _)
    | right ρ => exact ⟨ρ, hP₂.mapSimplex_injective ((hl₂ ρ).symm.trans e)⟩
  have hG₁ := isDrawnPart_juxtapose_left G₁ G₂
  have hG₂ := isDrawnPart_juxtapose_right G₁ G₂
  refine ⟨h₁.size, fun c top => ?_, fun h c q hq => ?_, fun h ρ u hu hc => ?_⟩
  · induction c using Fin.addCases with
    | left c => exact legs_part hP₁ hG₁ h₁ hl₁ hp₁ hr₁ c top
    | right c => exact legs_part hP₂ hG₂ h₂ hl₂ hp₂ hr₂ c top
  · induction c using Fin.addCases with
    | left c => exact coupon_part hP₁ hG₁ h₁ hp₁ h c hq
    | right c => exact coupon_part hP₂ hG₂ h₂ hp₂ h c hq
  · induction ρ using Fin.addCases with
    | left ρ => exact strand_part hP₁ hG₁ h₁ hl₁ h ρ hu hc
    | right ρ => exact strand_part hP₂ hG₂ h₂ hl₂ h ρ hu hc

include hv hl₁ hl₂ hp₁ hp₂ in
/-- **The dual of a disjoint union.**  Two graphs along the duals of the parts, side by side, lie
along the dual of the whole. -/
theorem isAlongDual_juxtapose (h₁ : IsAlongDual t₁ G₁ line₁ point₁)
    (h₂ : IsAlongDual t₂ G₂ line₂ point₂) :
    IsAlongDual (R := R₁.sum R₂) (R' := R₁'.sum R₂') t (G₁.juxtapose G₂ gap_mem) line point := by
  obtain ⟨φ₁, m₁, r₁, h₁⟩ := isAlongDual_iff.1 h₁
  obtain ⟨φ₂, m₂, r₂, h₂⟩ := isAlongDual_iff.1 h₂
  have hr := max_lt h₁.size.2 h₂.size.2
  obtain ⟨φ₁, m₁, h₁⟩ := h₁.exists_larger (le_max_left r₁ r₂) hr
  obtain ⟨φ₂, m₂, h₂⟩ := h₂.exists_larger (le_max_right r₁ r₂) hr
  obtain ⟨φ, m, q₁, q₂⟩ := exists_isMove_union hP₁ hP₂ hv m₁ m₂
  exact isAlongDual_iff.2 ⟨φ, m, _, isPictured_juxtapose q₁ q₂ hv hl₁ hl₂ hp₁ hp₂ h₁ h₂⟩

end Union

end FurtherTheorems.GeneralisedOrbifolds

end
