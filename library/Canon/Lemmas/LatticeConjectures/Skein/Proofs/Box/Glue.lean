/-
Loose data glued from filled boxes and the data outside them.
-/
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Box.Pieces
import Canon.Lemmas.RibbonGraph.Assembly

/-!
# Loose data glued from filled boxes

Diagrams in boxes and the data outside the boxes glue to loose data of a closed diagram whose
figure is the union of the figures.

## Main results

* `LatticeConjectures.Skein.exists_isLoose_boxes`: the glued data.
* `LatticeConjectures.Skein.shapePoints_subset_of_figure_eq`: where the points of glued data lie.
* `LatticeConjectures.Skein.IsOuter.mem_map_of_mem_box`: the outer data meet each box only in
  points of the figure of every diagram in it.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB RibbonGraphB.Chain RibbonGraphB.Exists
open scoped ContDiff Topology

universe v u

noncomputable section

namespace LatticeConjectures.Skein

/-- A leg of moved data is a leg of the data. -/
theorem isLegAt_of_mapSpace {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {γ ν : ℝ → ℝ × ℝ × ℝ}
    {κ : ℝ × ℝ → ℝ × ℝ × ℝ} {e top : Bool} {x : ℝ} (hΘ : Differentiable ℝ Θ)
    (hinj : Function.Injective Θ)
    (hdet : 0 < det3 (fderiv ℝ Θ (κ (x, level top)) (1, 0, 0))
      (fderiv ℝ Θ (κ (x, level top)) (0, 1, 0)) (fderiv ℝ Θ (κ (x, level top)) (0, 0, 1)))
    (hγ : Differentiable ℝ γ) (hκ : Differentiable ℝ κ)
    (h : IsLegAt (fun s => Θ (γ s)) (fun s => fderiv ℝ Θ (γ s) (ν s)) (fun q => Θ (κ q))
      e top x) :
    IsLegAt γ ν κ e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  have h1' : γ (level e) = κ (x, level top) := hinj h1
  rw [deriv_comp_space (hΘ _) (hγ _), fderiv_comp_space (hΘ _) (hκ _),
    fderiv_comp_space (hΘ _) (hκ _), h1'] at h2
  refine ⟨h1', ⟨a, b, hb, injective_of_det3_pos _ hdet ?_⟩, ?_⟩
  · rw [map_smul, map_add, map_smul, map_smul]
    exact h2
  have h4 : 0 < det3 (fderiv ℝ (fun q => Θ (κ q)) (x, level top) (1, 0))
      (fderiv ℝ (fun q => Θ (κ q)) (x, level top) (0, 1))
      (fderiv ℝ Θ (γ (level e)) (ν (level e))) := h3
  rw [fderiv_comp_space (hΘ _) (hκ _), fderiv_comp_space (hΘ _) (hκ _), h1', det3_map] at h4
  exact (mul_pos_iff_of_pos_left hdet).1 h4

/-- A figure is determined by its image under an injective map of space with injective
differentials. -/
theorem figure_map_injective {C : Type u} [Category.{v} C] {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (hinj : Function.Injective Θ) (hd : ∀ x, Function.Injective (fderiv ℝ Θ x)) :
    Function.Injective (Figure.map Θ : Figure C → Figure C) := by
  intro F G h
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine Prod.ext (Set.image_injective.2 ?_ h1) (Set.image_injective.2 ?_ h2)
  · rintro ⟨x, v, w, c⟩ ⟨x', v', w', c'⟩ hz
    simp only [Prod.mk.injEq] at hz
    obtain ⟨hx, hv, hw, rfl⟩ := hz
    obtain rfl := hinj hx
    rw [hd x hv, hd x hw]
  · rintro ⟨f, a⟩ ⟨g, b⟩ hw
    simp only [Prod.mk.injEq] at hw
    obtain ⟨hf, rfl⟩ := hw
    rw [hinj.comp_left hf]

end LatticeConjectures.Skein

namespace LatticeConjectures.Skein

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] {ι : Type}
  {σ : ι → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {A B : ι → Boundary C}

namespace Filling

variable (F : Filling σ A B)

/-- The coupons: those outside the boxes and those of the diagrams. -/
abbrev Coupon : Type :=
  Fin F.outer.graph.coupons ⊕ Σ j, Fin (F.inner j).graph.coupons

/-- The squares of the coupons. -/
def plaque : F.Coupon → ℝ × ℝ → ℝ × ℝ × ℝ
  | .inl c => F.outer.plaque c
  | .inr c => fun q => σ c.1 ((F.inner c.1).plaque c.2 q)

/-- The colours of the coupons. -/
def arrow : F.Coupon → Arrow C
  | .inl c => Arrow.mk (F.outer.colouring.coupon c)
  | .inr c => Arrow.mk ((F.inner c.1).colouring.coupon c.2)

/-- The bases at a base of a coupon. -/
def legs : F.Coupon → Bool → List (F.Piece × Bool)
  | .inl c, top => (F.outer.graph.legs c top).map fun b => (.inl b.1, b.2)
  | .inr c, top => ((F.inner c.1).graph.legs c.2 top).map fun b => (.inr ⟨c.1, b.1⟩, b.2)

/-- No base occurs twice at one side of a coupon. -/
theorem legs_nodup (c : F.Coupon) (top : Bool) : (F.legs c top).Nodup := by
  rcases c with c | c <;>
    refine (RibbonGraphB.legs_nodup _ _ _).map ?_ <;>
    rintro ⟨r, e⟩ ⟨r', e'⟩ h <;> simp_all

/-- A base is at one side of one coupon at most. -/
theorem legs_disjoint (c : F.Coupon) (top : Bool) (c' : F.Coupon) (top' : Bool)
    (hne : (c, top) ≠ (c', top')) : (F.legs c top).Disjoint (F.legs c' top') := by
  intro z hz hz'
  rcases c with c | ⟨j, c⟩ <;> rcases c' with c' | ⟨j', c'⟩ <;>
    (obtain ⟨⟨r, e⟩, hb, rfl⟩ := List.mem_map.1 hz
     obtain ⟨⟨r', e'⟩, hb', he⟩ := List.mem_map.1 hz') <;>
    simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, false_and] at he
  · obtain ⟨rfl, rfl⟩ := he
    exact F.outer.graph.legs_disjoint c top c' top' (fun h => hne (by simp_all)) hb hb'
  · obtain ⟨h, rfl⟩ := he
    cases h
    exact (F.inner j).graph.legs_disjoint c top c' top' (fun h => hne (by simp_all)) hb hb'

/-- The bases at coupons are joined to no others. -/
theorem legs_unmatched (c : F.Coupon) (top : Bool) (z : F.Piece × Bool) (hz : z ∈ F.legs c top) :
    F.mate z = z := by
  rcases c with c | ⟨j, c⟩ <;> obtain ⟨⟨r, e⟩, hb, rfl⟩ := List.mem_map.1 hz
  · have ha : F.annular (.inl r) = false :=
      Bool.eq_false_iff.2 fun h => F.outer.graph.annular_not_leg r e c top h hb
    exact F.mate_of_not ha fun h => h.2 c top hb
  · have ha : F.annular (.inr ⟨j, r⟩) = false :=
      Bool.eq_false_iff.2 fun h => (F.inner j).graph.annular_not_leg r e c top h hb
    exact F.mate_of_not ha fun h => h.2 c top hb

/-- The colour of a coupon goes between the colours of the bases at its two sides. -/
theorem arrow_eq (c : F.Coupon) :
    (F.arrow c).left = tensorList ((F.legs c false).map (pieceColour F.dir F.col true)) ∧
      (F.arrow c).right = tensorList ((F.legs c true).map (pieceColour F.dir F.col false)) := by
  rcases c with c | c <;> simp only [legs, List.map_map] <;> exact ⟨rfl, rfl⟩

/-- The squares of the diagrams lie in the boxes. -/
theorem plaque_mem_Icc (j : ι) (c : Fin (F.inner j).graph.coupons) {q : ℝ × ℝ}
    (hq : q ∈ unitSquare) : (F.inner j).plaque c q ∈ Icc (0 : ℝ × ℝ × ℝ) 1 :=
  interior_subset (openCube_subset_interior_cube ((F.inner j).plaque_mem_openCube c q hq))

/-- The squares are smooth. -/
theorem plaque_contDiff (c : F.Coupon) : ContDiff ℝ ∞ (F.plaque c) := by
  rcases c with c | c
  · exact F.isOuter.plaque_contDiff c
  · exact (F.boxes.contDiff c.1).comp ((F.inner c.1).plaque_contDiff c.2)

/-- The squares are immersed. -/
theorem plaque_immersion (c : F.Coupon) (q : ℝ × ℝ) (hq : q ∈ unitSquare) :
    Function.Injective (fderiv ℝ (F.plaque c) q) := by
  rcases c with c | c
  · exact F.isOuter.plaque_immersion c q hq
  · intro v w hvw
    change fderiv ℝ (fun q => σ c.1 ((F.inner c.1).plaque c.2 q)) q v =
      fderiv ℝ (fun q => σ c.1 ((F.inner c.1).plaque c.2 q)) q w at hvw
    rw [fderiv_comp_space (F.boxes.differentiable _ _)
        (((F.inner c.1).plaque_contDiff c.2).differentiable (by simp) _),
      fderiv_comp_space (F.boxes.differentiable _ _)
        (((F.inner c.1).plaque_contDiff c.2).differentiable (by simp) _)] at hvw
    exact (F.inner c.1).plaque_immersion c.2 q hq (F.boxes.injective_fderiv _ _ hvw)

/-- The squares are embedded and disjoint. -/
theorem plaque_injective (c c' : F.Coupon) (q q' : ℝ × ℝ) (hq : q ∈ unitSquare)
    (hq' : q' ∈ unitSquare) (h : F.plaque c q = F.plaque c' q') : c = c' ∧ q = q' := by
  rcases c with c | ⟨j, c⟩ <;> rcases c' with c' | ⟨j', c'⟩
  · obtain ⟨rfl, rfl⟩ := F.isOuter.plaque_injective c c' q hq q' hq' h
    exact ⟨rfl, rfl⟩
  · exact absurd ⟨_, F.plaque_mem_Icc j' c' hq', h.symm⟩ (F.isOuter.plaque_box j' c q hq)
  · exact absurd ⟨_, F.plaque_mem_Icc j c hq, h⟩ (F.isOuter.plaque_box j c' q' hq')
  · obtain ⟨rfl, hx⟩ :=
      F.boxes.eq_of_eq (F.plaque_mem_Icc j c hq) (F.plaque_mem_Icc j' c' hq') h
    obtain ⟨rfl, rfl⟩ := (F.inner j).plaque_injective c c' q q' hq hq' hx
    exact ⟨rfl, rfl⟩

/-- A piece meets a square only at a base at that side of the coupon. -/
theorem curve_plaque (p : F.Piece) (c : F.Coupon) (s : ℝ) (q : ℝ × ℝ)
    (hs : s ∈ Icc (0 : ℝ) 1) (hq : q ∈ unitSquare) (h : F.curve p s = F.plaque c q) :
    ∃ e top, (p, e) ∈ F.legs c top ∧ s = level e ∧ q.2 = level top := by
  rcases p with r | ⟨j, r⟩ <;> rcases c with c | ⟨i, c⟩
  · obtain ⟨e, top, hm, h1, h2⟩ := F.isOuter.strand_plaque r c s hs q hq h
    exact ⟨e, top, List.mem_map.2 ⟨_, hm, rfl⟩, h1, h2⟩
  · obtain ⟨e, top, a, ha, rfl, -, hp⟩ :=
      F.exists_partner_of_mem (j := i) hs ⟨_, F.plaque_mem_Icc i c hq, h.symm⟩
    have hx : (F.inner i).plaque c q = facePoint top a.1 := F.boxes.injOn i
      (F.plaque_mem_Icc i c hq) (facePoint_mem (Boundary.mem_openSquare _ _ ha))
      (h.symm.trans hp)
    exact absurd (hx ▸ (F.inner i).plaque_mem_openCube c q hq) (facePoint_notMem_openCube _ _)
  · exact absurd ⟨_, F.strand_mem_Icc j r hs, h⟩ (F.isOuter.plaque_box j c q hq)
  · obtain ⟨rfl, hx⟩ :=
      F.boxes.eq_of_eq (F.strand_mem_Icc j r hs) (F.plaque_mem_Icc i c hq) h
    obtain ⟨e, top, hm, h1, h2⟩ := (F.inner j).strand_plaque r c s q hs hq hx
    exact ⟨e, top, List.mem_map.2 ⟨_, hm, rfl⟩, h1, h2⟩

/-- The bases at coupons are attached as legs. -/
theorem legs_attached (c : F.Coupon) (top : Bool) :
    ∃ xs : List ℝ, xs.SortedLT ∧ (∀ x ∈ xs, x ∈ Ioo (0 : ℝ) 1) ∧
      List.Forall₂ (fun z x => IsLegAt (F.curve z.1) (F.frame z.1) (F.plaque c) z.2 top x)
        (F.legs c top) xs := by
  rcases c with c | ⟨j, c⟩
  · obtain ⟨xs, h1, h2, h3⟩ := F.isOuter.legs_attached c top
    exact ⟨xs, h1, h2, List.forall₂_map_left_iff.2 h3⟩
  · obtain ⟨xs, h1, h2, h3⟩ := (F.inner j).legs_attached c top
    refine ⟨xs, h1, h2, List.forall₂_map_left_iff.2 (h3.imp fun b x hb => ?_)⟩
    exact hb.mapSpace (F.boxes.differentiable j) (F.boxes.det_pos j _)
      (((F.inner j).strand_contDiff b.1).differentiable (by simp))
      (((F.inner j).plaque_contDiff c).differentiable (by simp))

/-- Every base is joined to another or is at a coupon. -/
theorem exists_leg_or_partner (z : F.Piece × Bool) :
    F.mate z ≠ z ∨ ∃ c top, z ∈ F.legs c top := by
  cases ha : F.annular z.1
  · by_cases hz : F.IsOpenBase z
    · obtain ⟨z', hz'⟩ := F.exists_partner hz
      exact Or.inl fun h => hz'.1 ((F.mate_of_isPartner hz').symm.trans h)
    · right
      rcases z with ⟨r | ⟨j, r⟩, e⟩
      · obtain ⟨c, top, hm⟩ : ∃ c top, (r, e) ∈ F.outer.graph.legs c top := by
          by_contra hc
          push Not at hc
          exact hz ⟨ha, hc⟩
        exact ⟨.inl c, top, List.mem_map.2 ⟨_, hm, rfl⟩⟩
      · obtain ⟨c, top, hm⟩ : ∃ c top, (r, e) ∈ (F.inner j).graph.legs c top := by
          by_contra hc
          push Not at hc
          exact hz ⟨ha, hc⟩
        exact ⟨.inr ⟨j, c⟩, top, List.mem_map.2 ⟨_, hm, rfl⟩⟩
  · exact Or.inl (by rw [F.mate_of_annular ha]; exact turn_ne z)

variable [Finite ι]

/-- A map of space with positive Jacobian that carries the pieces into upright data in the cube
gives an assembly. -/
def assembly {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiff ℝ ∞ Θ) (hinj : Function.Injective Θ)
    (hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1)))
    (hup : ∀ c, IsUpright fun q => Θ (F.plaque c q)) (hcube : range Θ ⊆ openCube) :
    Assembly (Boundary.empty : Boundary C) Boundary.empty F.Piece F.Coupon where
  M := F.matching
  dir := F.dir
  col := F.col
  legs := F.legs
  arrow := F.arrow
  curve p s := Θ (F.curve p s)
  frame p s := fderiv ℝ Θ (F.curve p s) (F.frame p s)
  plaque c q := Θ (F.plaque c q)
  legs_nodup := F.legs_nodup
  legs_disjoint := F.legs_disjoint
  legs_unmatched := F.legs_unmatched
  mate_col := F.mate_col
  mate_dir := F.mate_dir
  arrow_left c := (F.arrow_eq c).1
  arrow_right c := (F.arrow_eq c).2
  curve_contDiff p := hΘ.comp (F.curve_contDiff p)
  frame_contDiff p := contDiff_fderiv_comp_apply hΘ (F.curve_contDiff p) (F.frame_contDiff p)
  plaque_contDiff c := hΘ.comp (F.plaque_contDiff c)
  fits_curve x hx := (F.fits x hx).mono fun t ht => congrArg Θ ht.1
  fits_frame x hx := (F.fits x hx).mono fun t ht => by
    have h1 := ht.1
    have h2 := ht.2
    simp only [trav] at h1 h2 ⊢
    change F.curve x.1 _ = F.curve (F.mate (turn x)).1 _ at h1
    change F.frame x.1 _ = F.frame (F.mate (turn x)).1 _ at h2
    change fderiv ℝ Θ (F.curve x.1 _) (F.frame x.1 _) =
      fderiv ℝ Θ (F.curve (F.mate (turn x)).1 _) (F.frame (F.mate (turn x)).1 _)
    rw [h1, h2]
    rfl
  independent p s hs := by
    show LinearIndependent ℝ ![deriv (fun s => Θ (F.curve p s)) s, _]
    rw [deriv_comp_space (hΘ.differentiable (by simp) _)
      ((F.curve_contDiff p).differentiable (by simp) _)]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    rw [← map_smul, ← map_smul, ← map_add] at hab
    exact LinearIndependent.pair_iff.1 (F.independent p s hs) a b
      (injective_of_det3_pos _ (hdet _) (hab.trans (map_zero _).symm))
  curve_injective p p' s s' hs hs' h := F.curve_injective p p' s s' hs hs' (hinj h)
  plaque_upward c q hq := hup c q hq
  plaque_immersion c q hq := by
    intro v w hvw
    rw [fderiv_comp_space (hΘ.differentiable (by simp) _)
        ((F.plaque_contDiff c).differentiable (by simp) _),
      fderiv_comp_space (hΘ.differentiable (by simp) _)
        ((F.plaque_contDiff c).differentiable (by simp) _)] at hvw
    exact F.plaque_immersion c q hq (injective_of_det3_pos _ (hdet _) hvw)
  plaque_injective c c' q q' hq hq' h := F.plaque_injective c c' q q' hq hq' (hinj h)
  plaque_mem_openCube _ _ _ := hcube (mem_range_self _)
  curve_plaque p c s q hs hq h := F.curve_plaque p c s q hs hq (hinj h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := F.legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun z x hz => hz.mapSpace (hΘ.differentiable (by simp)) (hdet _)
      ((F.curve_contDiff z.1).differentiable (by simp))
      ((F.plaque_contDiff c).differentiable (by simp))⟩
  curve_mem_openCube _ _ _ _ := hcube (mem_range_self _)
  outer_end z hz hl := by
    rcases F.exists_leg_or_partner z with h | ⟨c, top, h⟩
    · exact absurd hz h
    · exact absurd h (hl c top)
  boundary_covered top a ha := by cases top <;> simp [Boundary.empty] at ha

/-- The figure of the pieces and coupons. -/
def figure : Figure C :=
  ({w | ∃ p, ∃ s ∈ Icc (0 : ℝ) 1, ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ c : ℝ,
      w = (F.curve p s, (a * outward (F.dir p)) • deriv (F.curve p) s,
        b • F.frame p s + c • deriv (F.curve p) s, F.col p)},
    range fun κ => (unitSquare.domRestrict (F.plaque κ), F.arrow κ))

omit [Finite ι] in
/-- The figure of the pieces is the union of the figures. -/
theorem figure_eq :
    F.figure = shapeFigure F.outer ⊔ ⨆ j, (F.inner j).figure.map (σ j) := by
  have hd : ∀ j r s, deriv (fun s => σ j ((F.inner j).strand r s)) s =
      fderiv ℝ (σ j) ((F.inner j).strand r s) (deriv ((F.inner j).strand r) s) := fun j r s =>
    deriv_comp_space (F.boxes.differentiable j _)
      (((F.inner j).strand_contDiff r).differentiable (by simp) _)
  refine Prod.ext ?_ ?_
  · ext w
    simp only [figure, shapeFigure, Diagram.figure, Diagram.strandFigure, Figure.map, Prod.fst_sup,
      Prod.fst_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion, mem_image,
      mem_ofPred_eq]
    constructor
    · rintro ⟨r | ⟨j, r⟩, s, hs, a, ha, b, hb, c, rfl⟩
      · exact Or.inl ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      · refine Or.inr ⟨j, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        simp only [curve, frame, dir, col, map_add, map_smul, hd]
    · rintro (⟨r, s, hs, a, ha, b, hb, c, rfl⟩ | ⟨j, _, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩)
      · exact ⟨.inl r, s, hs, a, ha, b, hb, c, rfl⟩
      · refine ⟨.inr ⟨j, r⟩, s, hs, a, ha, b, hb, c, ?_⟩
        simp only [curve, frame, dir, col, map_add, map_smul, hd]
  · ext w
    simp only [figure, shapeFigure, Diagram.figure, Diagram.couponFigure, Figure.map, Prod.snd_sup,
      Prod.snd_iSup, iSup_eq_iUnion, sup_eq_union, mem_union, mem_iUnion, mem_image, mem_range]
    constructor
    · rintro ⟨c | ⟨j, c⟩, rfl⟩
      · exact Or.inl ⟨c, rfl⟩
      · exact Or.inr ⟨j, _, ⟨c, rfl⟩, rfl⟩
    · rintro (⟨c, rfl⟩ | ⟨j, _, ⟨c, rfl⟩, rfl⟩)
      · exact ⟨.inl c, rfl⟩
      · exact ⟨.inr ⟨j, c⟩, rfl⟩

/-- The data of the chains of an assembly of the pieces, run through in space. -/
abbrev mergedShape (T : Assembly (Boundary.empty : Boundary C) Boundary.empty F.Piece F.Coupon) :
    Shape C :=
  Shape.mk T.graph T.diagram.colouring (fun r => T.M.merged F.curve (T.chain r))
    (fun r => T.M.merged F.frame (T.chain r))
    fun c => F.plaque ((Finite.equivFin F.Coupon).symm c)

/-- A map of space with positive Jacobian into the cube makes all coupons of a filling point
upwards. -/
theorem exists_straighteningMap : ∃ Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ Θ ∧
    Function.Injective Θ ∧ (∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0)) (fderiv ℝ Θ x (0, 1, 0))
      (fderiv ℝ Θ x (0, 0, 1))) ∧ (∀ c, IsUpright fun q => Θ (F.plaque c q)) ∧
      range Θ ⊆ openCube := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin F.Coupon
  let S₀ : Shape C := Shape.mk ⟨0, n, Fin.elim0, Fin.elim0, fun _ _ => [],
      fun _ _ => List.nodup_nil, fun _ _ _ _ _ _ h => (List.not_mem_nil h).elim,
      fun r => r.elim0⟩
    ⟨fun r => r.elim0, fun _ => 𝟙 (𝟙_ C)⟩ (fun r => r.elim0) (fun r => r.elim0)
    fun c => F.plaque (e.symm c)
  have hS₀ : S₀.IsLoose := by
    refine ⟨fun b => b.1.elim0, fun r => r.elim0, fun r => r.elim0,
      fun c => F.plaque_contDiff _, fun r => r.elim0, fun c q hq => F.plaque_immersion _ q hq,
      fun r => r.elim0, fun r => r.elim0, ?_, fun r => r.elim0, fun c top => ⟨[], ?_⟩⟩
    · intro c c' q hq q' hq' h
      obtain ⟨h1, h2⟩ := F.plaque_injective _ _ q q' hq hq' h
      exact ⟨e.symm.injective h1, h2⟩
    · exact ⟨List.Pairwise.nil.sortedLT, by simp, List.Forall₂.nil⟩
  obtain ⟨Θ, hΘ, hinj, hdet, hup, hcube⟩ := exists_straightening hS₀
  refine ⟨Θ, hΘ, hinj, hdet, fun c => ?_, hcube⟩
  have h : IsUpright fun q => Θ (F.plaque (e.symm (e c)) q) := hup (e c)
  rwa [Equiv.symm_apply_apply] at h

/-- The data of the chains of a filling are loose, and their figure is that of the pieces. -/
theorem isLoose_mergedShape {Θ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΘ : ContDiff ℝ ∞ Θ)
    (hinj : Function.Injective Θ) (hdet : ∀ x, 0 < det3 (fderiv ℝ Θ x (1, 0, 0))
      (fderiv ℝ Θ x (0, 1, 0)) (fderiv ℝ Θ x (0, 0, 1)))
    (hup : ∀ c, IsUpright fun q => Θ (F.plaque c q)) (hcube : range Θ ⊆ openCube) :
    (F.mergedShape (F.assembly hΘ hinj hdet hup hcube)).IsLoose ∧
      shapeFigure (F.mergedShape (F.assembly hΘ hinj hdet hup hcube)) = F.figure := by
  let T := F.assembly hΘ hinj hdet hup hcube
  have hfitsC : T.M.Fits F.curve := fun x hx => (F.fits x hx).mono fun _ h => h.1
  have hfitsF : T.M.Fits F.frame := fun x hx => (F.fits x hx).mono fun _ h => h.2
  let S : Shape C := F.mergedShape T
  have hmove : S.move Θ = T.diagram.shape := rfl
  have hD := T.diagram.isLoose_shape
  rw [← hmove] at hD
  have hΘd : Differentiable ℝ Θ := hΘ.differentiable (by simp)
  have hsd : ∀ r, Differentiable ℝ (S.strand r) := fun r =>
    (hfitsC.contDiff_merged F.curve_contDiff _).differentiable (by simp)
  refine ⟨⟨hD.closed, fun r => hfitsC.contDiff_merged F.curve_contDiff _,
    fun r => hfitsF.contDiff_merged F.frame_contDiff _, fun c => F.plaque_contDiff _, ?_,
    fun c q hq => F.plaque_immersion _ q hq, fun r hr => ?_,
    fun r r' s hs s' hs' h => hD.strand_injective r r' s hs s' hs' (congrArg Θ h),
    fun c c' q hq q' hq' h => hD.plaque_injective c c' q hq q' hq' (congrArg Θ h),
    fun r c s hs q hq h => hD.strand_plaque r c s hs q hq (congrArg Θ h), fun c top => ?_⟩, ?_⟩
  · intro r s hs
    have h := hD.framing_independent r s hs
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    refine LinearIndependent.pair_iff.1 h a b ?_
    change a • deriv (fun s => Θ (S.strand r s)) s +
      b • fderiv ℝ Θ (S.strand r s) (S.framing r s) = 0
    rw [deriv_comp_space (hΘd _) (hsd r s), ← map_smul, ← map_smul, ← map_add, hab, map_zero]
  · exact ⟨fun s => Matching.merged_add_one (γ := F.curve) ((T.annular_iff r).1 hr) s,
      fun s => Matching.merged_add_one (γ := F.frame) ((T.annular_iff r).1 hr) s⟩
  · obtain ⟨xs, h1, h2, h3⟩ := hD.legs_attached c top
    exact ⟨xs, h1, h2, h3.imp fun b x hb => isLegAt_of_mapSpace hΘd hinj (hdet _) (hsd b.1)
      ((F.plaque_contDiff _).differentiable (by simp)) hb⟩
  · refine figure_map_injective hinj (fun x => injective_of_det3_pos _ (hdet x)) ?_
    rw [← shapeFigure_move Θ hsd fun r s _ => hΘd _, hmove, shapeFigure_shape, T.figure_diagram]
    refine Prod.ext ?_ ?_
    · ext w
      simp only [figure, Figure.map, mem_image, mem_ofPred_eq]
      constructor
      · rintro ⟨p, s, hs, a, ha, b, hb, c, rfl⟩
        refine ⟨_, ⟨p, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
        simp only [map_add, map_smul]
        rw [← deriv_comp_space (hΘd _) ((F.curve_contDiff p).differentiable (by simp) _)]
        rfl
      · rintro ⟨_, ⟨p, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
        refine ⟨p, s, hs, a, ha, b, hb, c, ?_⟩
        simp only [map_add, map_smul]
        rw [← deriv_comp_space (hΘd _) ((F.curve_contDiff p).differentiable (by simp) _)]
        rfl
    · simp only [figure, Figure.map, ← range_comp]
      rfl

/-- The glued data of a filling are loose, and their figure is that of the pieces. -/
theorem exists_isLoose : ∃ S : Shape C, S.IsLoose ∧ shapeFigure S = F.figure := by
  obtain ⟨Θ, hΘ, hinj, hdet, hup, hcube⟩ := F.exists_straighteningMap
  exact ⟨_, F.isLoose_mergedShape hΘ hinj hdet hup hcube⟩

end Filling

/-- **Gluing.** Diagrams in disjoint boxes and the data outside the boxes glue to loose data
whose figure is the union of the figures. -/
theorem exists_isLoose_boxes [Finite ι] (hσ : IsBoxes σ) {S : Shape C} (hS : IsOuter σ A B S)
    (Λ : ∀ j, Diagram (A j) (B j)) :
    ∃ S' : Shape C, S'.IsLoose ∧
      shapeFigure S' = shapeFigure S ⊔ ⨆ j, (Λ j).figure.map (σ j) := by
  choose Λ' hfig hstr using fun j => (Λ j).exists_isStraight
  obtain ⟨S', h1, h2⟩ := (⟨S, Λ', hσ, hS, hstr⟩ : Filling σ A B).exists_isLoose
  exact ⟨S', h1, by rw [h2, Filling.figure_eq]; simp only [hfig]⟩

/-- The points of outer data and diagrams in boxes lie in every set that contains the outer
points and the closed boxes. -/
theorem shapePoints_subset_of_figure_eq {S S' : Shape C} {P : ∀ j, Diagram (A j) (B j)}
    (h : shapeFigure S' = shapeFigure S ⊔ ⨆ j, (P j).figure.map (σ j)) {K : Set (ℝ × ℝ × ℝ)}
    (hSK : shapePoints S ⊆ K) (hσK : ∀ j, σ j '' Icc 0 1 ⊆ K) : shapePoints S' ⊆ K := by
  rw [shapePoints_eq_figure, h]
  rw [shapePoints_eq_figure] at hSK
  simp only [Prod.fst_sup, Prod.snd_sup, Prod.fst_iSup, Prod.snd_iSup, Figure.map, image_union,
    image_iUnion, iSup_eq_iUnion, sup_eq_union, union_subset_iff, iUnion₂_subset_iff,
    mem_union, mem_iUnion] at hSK ⊢
  refine ⟨⟨hSK.1, iUnion_subset fun j => ?_⟩, ?_⟩
  · rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩
    exact hσK j ⟨z.1, (P j).figure_subset_cube.1 z hz, rfl⟩
  · rintro w (hw | ⟨j, w₀, hw₀, rfl⟩)
    · exact hSK.2 w hw
    · rintro _ ⟨q, rfl⟩
      exact hσK j ⟨w₀.1 q, interior_subset
        (openCube_subset_interior_cube ((P j).figure_subset_cube.2 w₀ hw₀ q)), rfl⟩

/-- **The outer data meet the boxes in points of every filling.** A coloured point of the outer
data in a box is a point of the figure of every diagram in that box. -/
theorem IsOuter.mem_map_of_mem_box (hσ : IsBoxes σ) {S : Shape C} (hS : IsOuter σ A B S)
    (Λ : ∀ j, Diagram (A j) (B j)) {j : ι}
    {z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C} (hz : z ∈ (shapeFigure S).1)
    (hb : z.1 ∈ σ j '' Icc 0 1) : z ∈ ((Λ j).figure.map (σ j)).1 := by
  choose Λ' hfig hstr using fun j => (Λ j).exists_isStraight
  set F : Filling σ A B := ⟨S, Λ', hσ, hS, hstr⟩ with hF
  obtain ⟨r, s, hs, a, ha, b, hb', c, rfl⟩ := hz
  obtain ⟨e, top, p, hp, rfl, ho, hpos⟩ := F.exists_partner_of_mem (r := r) hs hb
  obtain ⟨z', hz'⟩ := F.exists_partner ho
  have hside := hz'.isRight_ne
  rcases z' with ⟨r' | ⟨i, r'⟩, e'⟩
  · exact absurd rfl hside
  have hji : i = j :=
    (hσ.eq_of_eq (F.strand_mem_Icc i r' (level_mem_Icc e'))
      (facePoint_mem (Boundary.mem_openSquare _ _ hp)) (hz'.2.2.2.trans hpos)).1
  subst hji
  obtain ⟨hc, hd, hev⟩ := hz'.joined
  have hcol : S.colouring.ribbon r = (Λ' i).colouring.ribbon r' := hc.symm
  have h0 := hev.self_of_nhds
  rw [neg_zero, fromEnd_zero, fromEnd_zero] at h0
  obtain ⟨h01, h02⟩ := h0
  have hD1 : HasDerivAt (fun t => F.curve (.inl r) (fromEnd e t))
      (outward e • deriv (S.strand r) (level e)) 0 := by
    have := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ)
      (((F.curve_contDiff (.inl r)).differentiable (by simp) _).hasDerivAt)
      (hasDerivAt_fromEnd e 0)
    rw [fromEnd_zero] at this
    exact this
  have hD2 : HasDerivAt (fun t => F.curve (.inr ⟨i, r'⟩) (fromEnd e' (-t)))
      ((-outward e') • deriv (F.curve (.inr ⟨i, r'⟩)) (level e')) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => fromEnd e' (-t)) (-outward e') 0 := by
      have := (hasDerivAt_fromEnd e' (-0)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).neg)
      simpa [Function.comp_def] using this
    have := HasDerivAt.scomp (𝕜 := ℝ) (0 : ℝ)
      (((F.curve_contDiff (.inr ⟨i, r'⟩)).differentiable (by simp) _).hasDerivAt) h1
    simp only [neg_zero, fromEnd_zero] at this
    exact this
  have hder : outward e • deriv (S.strand r) (level e) =
      (-outward e') • deriv (F.curve (.inr ⟨i, r'⟩)) (level e') :=
    hD1.unique (hD2.congr_of_eventuallyEq (hev.mono fun t ht => ht.1))
  have hsd : deriv (S.strand r) (level e) =
      (-(outward e * outward e')) • deriv (F.curve (.inr ⟨i, r'⟩)) (level e') := by
    have := congrArg (fun v => outward e • v) hder
    simp only [smul_smul, outward_mul_self, one_smul, mul_neg] at this
    exact this
  have hdir : outward (S.graph.dir r) * -(outward e * outward e') =
      outward ((Λ' i).graph.dir r') := by
    have hd' : ((Λ' i).graph.dir r' == !e') = (S.graph.dir r == e) := hd
    cases e <;> cases e' <;> cases hr : S.graph.dir r <;>
      cases hr' : (Λ' i).graph.dir r' <;> simp [hr, hr', outward] at hd' ⊢
  rw [← hfig i]
  refine ⟨((Λ' i).strand r' (level e'),
    (a * outward ((Λ' i).graph.dir r')) • deriv ((Λ' i).strand r') (level e'),
    b • (Λ' i).framing r' (level e') +
      (c * -(outward e * outward e')) • deriv ((Λ' i).strand r') (level e'),
    (Λ' i).colouring.ribbon r'), ⟨r', level e', level_mem_Icc e', a, ha, b, hb', _, rfl⟩, ?_⟩
  have hd2 : deriv (F.curve (.inr ⟨i, r'⟩)) (level e') =
      fderiv ℝ (σ i) ((Λ' i).strand r' (level e')) (deriv ((Λ' i).strand r') (level e')) :=
    deriv_comp_space (hσ.differentiable i _)
      (((Λ' i).strand_contDiff r').differentiable (by simp) _)
  simp only [Filling.curve, Filling.frame] at h01 h02
  rw [hsd, hd2, h01, h02, ← hcol, smul_smul, smul_smul, mul_assoc a, hdir]
  simp only [map_add, map_smul]
  rfl

end LatticeConjectures.Skein
