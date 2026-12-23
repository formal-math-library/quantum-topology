/-
The graphs that configurations draw in a thickened trivalent ribbon graph.
-/
import Canon.Lemmas.FusionTheory.WalkerWang.LocalConfig
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.Core
import Canon.Lemmas.LatticeConjectures.Skein.Model.CouponBend
import Canon.Lemmas.LatticeConjectures.Skein.Proofs.Model.StateShape

/-!
# The graphs of configurations

A configuration colours each ribbon of the standard graph by the label of its edge read along the
branching and each coupon by the vector of the vertex: the bent splitting at a splitting vertex
and the bent weighted fusion at a fusion vertex, turned round until the first leg of the drawing
is in its place. The graph is defined for every configuration; where the configuration is not
admissible the coupon is zero.

## Main definitions

* `LatticeConjectures.Skein.ThickGraph.vertexBasis`: the basis of the coupons at a vertex with
  given labels of the edges.
* `LatticeConjectures.Skein.ThickGraph.vertexCoupon`: the coupon of a local configuration.
* `LatticeConjectures.Skein.ThickGraph.stateOf`: the ribbon graph of a configuration in a chart.

## Main results

* `LatticeConjectures.Skein.ThickGraph.shapePoints_subset_core`,
  `LatticeConjectures.Skein.ThickGraph.support_stateOf_subset`: graphs of states lie in the core.
-/

open CategoryTheory MonoidalCategory CombinatorialMapB Set RibbonGraphB FusionTheory
open scoped ContDiff Manifold

noncomputable section

namespace LatticeConjectures.Skein.ThickGraph

universe u v w

variable {M D : Type u} [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D] {V E F : Type*}
  {Γ : CombinatorialMapB D V E F} (G : ThickGraph Γ) {dir : E → D}

variable (dir) in
/-- The ribbons are directed along the branching: forwards where it starts at the tail. -/
def alongBranching (e : E) : Bool :=
  decide (dir e = G.tail e)

/-- A dart starts its ribbon exactly when it is chosen by the branching. -/
theorem isHead_beq_alongBranching (hb : Γ.IsBranching dir) (d : D) :
    ((G.isHead d == G.alongBranching dir (Γ.edge d)) == false) =
      decide (dir (Γ.edge d) = d) := by
  by_cases ht : d = G.tail (Γ.edge d)
  · by_cases ho : dir (Γ.edge d) = d <;>
      simp [isHead, alongBranching, ← ht, ho]
  · have hf : G.tail (Γ.edge d) = Γ.flip d :=
      ((Γ.edge_eq_iff d _).1 (G.edge_tail _).symm).resolve_left (Ne.symm ht)
    by_cases ho : dir (Γ.edge d) = d
    · simp [isHead, alongBranching, hf, ho, (Γ.flip_ne d).symm]
    · simp [isHead, alongBranching, hf, hb.dir_edge_eq_flip ho, Γ.flip_ne, (Γ.flip_ne d).symm]

section Row

variable {C : Type w} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (Γ dir) in
/-- The object at a dart: the colour of its edge if the edge leaves there, else its dual. -/
def legObject (col : E → C) (d : D) : C :=
  if dir (Γ.edge d) = d then col (Γ.edge d) else (col (Γ.edge d))ᘁ

variable (Γ dir) in
/-- The three legs at the vertex of a dart, from left to right when the dart is the right one. -/
def legRow (col : E → C) (d : D) : C :=
  legObject Γ dir col (Γ.rot (Γ.rot d)) ⊗
    (legObject Γ dir col (Γ.rot d) ⊗ legObject Γ dir col d)

/-- The object of a coupon is the row of legs of the first leg of the drawing. -/
theorem coupColour_eq_legRow (hb : Γ.IsBranching dir) (col : E → C) (v : V) :
    G.coupColour (G.alongBranching dir) col v = legRow Γ dir col (G.base v) := by
  simp only [coupColour, legRow, legObject, List.map, tensorList,
    G.isHead_beq_alongBranching hb, decide_eq_true_eq]

variable [BraidedCategory C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The row of legs turned round by one place. -/
def legRowRotation (hΓ : Γ.IsTrivalent) (col : E → C) (d : D) :
    legRow Γ dir col d ≅ legRow Γ dir col (Γ.rot (Γ.rot d)) :=
  rotateLegs θ _ _ _ ≪≫ eqToIso (by simp only [legRow, hΓ.rot_rot_rot])

/-- The row of legs of a dart turned round to that of another dart at its vertex. -/
def legRowTo (hΓ : Γ.IsTrivalent) (col : E → C) {r d : D} (h : Γ.vert d = Γ.vert r) :
    legRow Γ dir col r ≅ legRow Γ dir col d :=
  if h0 : d = r then eqToIso (by rw [h0])
  else if h2 : d = Γ.rot (Γ.rot r) then legRowRotation θ hΓ col r ≪≫ eqToIso (by rw [h2])
  else legRowRotation θ hΓ col r ≪≫ legRowRotation θ hΓ col _ ≪≫ eqToIso (by
    rw [((hΓ.eq_or_eq_or_eq_of_vert_eq h).resolve_left h0).resolve_right h2, hΓ.rot_rot_rot])

end Row

variable {T : FusionTheory M} {C : Type w} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] {B : T.Braiding} {θ : 𝟭 C ≅ 𝟭 C} {S : M → C}
  (hb : Γ.IsBranching dir) (hΓ : Γ.IsTrivalent) (σ : Splittings B θ S)

/-- The root of a vertex. -/
def rootDart (v : V) : D :=
  (hb.existsUnique_isRoot hΓ v).choose

omit [DecidableEq D] in
/-- The root is a root at the vertex. -/
theorem rootDart_spec (v : V) :
    Γ.vert (rootDart hb hΓ v) = v ∧ Γ.IsRoot dir (rootDart hb hΓ v) :=
  (hb.existsUnique_isRoot hΓ v).choose_spec.1

variable (T) in
/-- The vectors at a vertex whose edges have the labels `col`. -/
abbrev VertexVector (col : E → M) (v : V) : Type :=
  T.V (col (Γ.edge (Γ.firstLeg dir (rootDart hb hΓ v))))
    (col (Γ.edge (Γ.secondLeg dir (rootDart hb hΓ v)))) (col (Γ.edge (rootDart hb hΓ v)))

variable (T) in
/-- The state of a vertex with a vector. -/
abbrev vertexState (col : E → M) (v : V) (x : VertexVector T hb hΓ col v) : Σ a b c, T.V a b c :=
  ⟨_, _, _, x⟩

/-- The coupons of a vertex in the row of legs that ends at its root: bent weighted fusions where
the root leaves, bent splittings where it arrives. -/
def rootBasis (col : E → M) {r : D} (hr : Γ.IsRoot dir r) :
    Module.Basis (T.V (col (Γ.edge (Γ.firstLeg dir r))) (col (Γ.edge (Γ.secondLeg dir r)))
      (col (Γ.edge r))) ℂ (𝟙_ C ⟶ legRow Γ dir (fun e => S (col e)) r) :=
  if ho : dir (Γ.edge r) = r then
    (σ.fusionCoupon _ _ _).map (Linear.homCongr ℂ (Iso.refl _) (eqToIso (by
      have hf : Γ.firstLeg dir r = Γ.rot r := if_pos ho
      have hs : Γ.secondLeg dir r = Γ.rot (Γ.rot r) := if_pos ho
      rw [hf, hs]
      simp only [legRow, legObject, if_pos ho, if_neg (hr.1.1 ho), if_neg (hr.2.1 ho)])))
  else
    (σ.splitCoupon _ _ _).map (Linear.homCongr ℂ (Iso.refl _) (eqToIso (by
      have hf : Γ.firstLeg dir r = Γ.rot (Γ.rot r) := if_neg ho
      have hs : Γ.secondLeg dir r = Γ.rot r := if_neg ho
      rw [hf, hs]
      simp only [legRow, legObject, if_neg ho,
        if_pos (of_not_not fun h => ho (hr.1.2 h)), if_pos (of_not_not fun h => ho (hr.2.2 h))])))

/-- The coupons at a vertex whose edges have the labels `col`. -/
def vertexBasis (col : E → M) (v : V) :
    Module.Basis (VertexVector T hb hΓ col v) ℂ
      (𝟙_ C ⟶ G.coupColour (G.alongBranching dir) (fun e => S (col e)) v) :=
  (rootBasis σ col (rootDart_spec hb hΓ v).2).map (Linear.homCongr ℂ (Iso.refl _)
    (legRowTo θ hΓ _ (d := G.base v)
        ((G.vert_base v).trans (rootDart_spec hb hΓ v).1.symm) ≪≫
      eqToIso (G.coupColour_eq_legRow hb _ v).symm))

variable [DecidableEq V]

/-- The coupon of a local configuration at a vertex whose edges have the labels `col`: the vector
of the basis of its state, and zero if it has none with these labels. -/
def vertexCoupon (col : E → M) (v : V) (l : T.LocalConfig Γ v) :
    𝟙_ C ⟶ G.coupColour (G.alongBranching dir) (fun e => S (col e)) v :=
  ∑ x, if l = stateConfig Γ dir v (vertexState T hb hΓ col v x) then
    G.vertexBasis hb hΓ σ col v x else 0

/-- The coupon of the local configuration of a vector is the vector of the basis. -/
theorem vertexCoupon_stateConfig (col : E → M) (v : V) (x : VertexVector T hb hΓ col v) :
    G.vertexCoupon hb hΓ σ col v (stateConfig Γ dir v (vertexState T hb hΓ col v x)) =
      G.vertexBasis hb hΓ σ col v x := by
  rw [vertexCoupon, Finset.sum_eq_single x]
  · rw [if_pos rfl]
  · intro y _ hy
    rw [if_neg fun h => hy (by simpa using (stateConfig_injective hb hΓ v h).symm)]
  · simp

variable (dir) in
/-- The labels of the edges of a configuration, read along the branching. -/
def configLabel (c : (x : E ⊕ V) → T.SiteBasis Γ x) (e : E) : M :=
  T.dartLabel Γ c (dir e)

omit [DecidableEq V] in
/-- Where a configuration is admissible, it has the local configuration of a vector with its
labels. -/
theorem exists_localConfig_eq_vertexState (c : (x : E ⊕ V) → T.SiteBasis Γ x) {v : V}
    (hc : T.IsAdmissibleAt Γ dir c v) :
    ∃ x, localConfig Γ dir c v =
      stateConfig Γ dir v (vertexState T hb hΓ (configLabel dir c) v x) := by
  obtain ⟨hrv, hr⟩ := rootDart_spec hb hΓ v
  obtain ⟨⟨a, b, k, y⟩, hy⟩ := (isAdmissibleAt_iff_exists_stateConfig hb hΓ c v).1 hc
  obtain ⟨e0, e1, e2⟩ := stateLabel_root hb hΓ hr (⟨a, b, k, y⟩ : Σ a b c, T.V a b c)
  have hl : ∀ d, Γ.vert d = v → configLabel dir c (Γ.edge d) =
      stateLabel Γ dir (⟨a, b, k, y⟩ : Σ a b c, T.V a b c) d := fun d hd =>
    congrFun (congrArg (·.1) hy) ⟨d, hd⟩
  have hfv : Γ.vert (Γ.firstLeg dir (rootDart hb hΓ v)) = v := by
    unfold firstLeg; split_ifs <;> simp [Γ.vert_rot_apply, hrv]
  have hsv : Γ.vert (Γ.secondLeg dir (rootDart hb hΓ v)) = v := by
    unfold secondLeg; split_ifs <;> simp [Γ.vert_rot_apply, hrv]
  obtain rfl : a = configLabel dir c (Γ.edge (Γ.firstLeg dir (rootDart hb hΓ v))) :=
    e1.symm.trans (hl _ hfv).symm
  obtain rfl : b = configLabel dir c (Γ.edge (Γ.secondLeg dir (rootDart hb hΓ v))) :=
    e2.symm.trans (hl _ hsv).symm
  obtain rfl : k = configLabel dir c (Γ.edge (rootDart hb hΓ v)) :=
    e0.symm.trans (hl _ hrv).symm
  exact ⟨y, hy⟩

section Graph

variable [Fintype V] [Fintype E]

/-- The loose data of a configuration. -/
abbrev configShape (c : (x : E ⊕ V) → T.SiteBasis Γ x) : Shape C :=
  G.stateShape hΓ (G.alongBranching dir) (fun e => S (configLabel dir c e))
    fun v => G.vertexCoupon hb hΓ σ (configLabel dir c) v (localConfig Γ dir c v)

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [DecidableEq V] in
/-- A state graph lies in the core. -/
theorem shapePoints_subset_core (up : E → Bool) (col : E → C)
    (φ : ∀ v, 𝟙_ C ⟶ G.coupColour up col v) :
    shapePoints (G.stateShape hΓ up col φ) ⊆ G.core := by
  have hleg : ∀ (d : D) (y : ℝ), y ∈ Ioo (-(1 / 2) : ℝ) (5 / 4) →
      ((legPosition Γ G.base d, y, 0) : ℝ × ℝ × ℝ) ∈ vertexCoreDom := fun d y hy => by
    obtain ⟨h1, h2⟩ := legPosition_mem Γ G.base d
    exact ⟨⟨by linarith, by linarith⟩, hy, by norm_num, by norm_num⟩
  rintro p (hp | hp) <;> simp only [mem_iUnion, mem_image] at hp
  · obtain ⟨r, s, -, rfl⟩ := hp
    obtain ⟨h0, h1⟩ := edgeParam_mem s
    rcases G.corePoint_cases ((Fintype.equivFin E).symm r) (edgeParam s) with
      ⟨ht, he⟩ | ⟨ht, he⟩ | ⟨ht, he⟩ <;>
      refine (?_ : G.corePoint ((Fintype.equivFin E).symm r) (edgeParam s) ∈ G.core) <;>
      rw [he]
    · exact G.vertexMap_mem_core (hleg _ _ ⟨by linarith, by linarith⟩)
    · exact G.bandMap_mem_core ⟨ht, ⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
    · exact G.vertexMap_mem_core (hleg _ _ ⟨by linarith, by linarith⟩)
  · obtain ⟨c, q, -, rfl⟩ := hp
    refine G.vertexMap_mem_core ?_
    obtain ⟨h1, h2⟩ := bend_mem (2 * q.1 - 1)
    obtain ⟨h3, h4⟩ := bend_mem (2 * q.2 - 1)
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [couponSquare] <;> linarith

variable {Em : Type*} [NormedAddCommGroup Em] [NormedSpace ℝ Em] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ Em H} {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]
  [IsManifold I ∞ Y] {o : Manifold.Orientation I Y} {χ : ℝ × ℝ × ℝ → Y} {N : Set (ℝ × ℝ × ℝ)}
  (hχ : IsSpaceChart o χ N) (hN : G.core ⊆ N)

/-- The ribbon graph of a configuration in a manifold into which the core is embedded. -/
def stateOf (c : (x : E ⊕ V) → T.SiteBasis Γ x) : InManifold C o :=
  looseGraph (S := G.configShape hb hΓ σ c) hχ
    (G.stateShape_isLoose hΓ _ _ _)
    ((G.shapePoints_subset_core hΓ _ _ _).trans hN)

/-- The figure of the graph of a configuration. -/
theorem figure_stateOf (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (G.stateOf hb hΓ σ hχ hN c).figure =
      Figure.image I χ (shapeFigure (G.configShape hb hΓ σ c)) :=
  figure_looseGraph hχ _ _

/-- The graph of a configuration lies in the image of the core. -/
theorem support_stateOf_subset (c : (x : E ⊕ V) → T.SiteBasis Γ x) :
    (G.stateOf hb hΓ σ hχ hN c).support ⊆ χ '' G.core := by
  rw [support_of_figure_eq (G.figure_stateOf hb hΓ σ hχ hN c)]
  exact image_mono (G.shapePoints_subset_core hΓ _ _ _)

end Graph

end LatticeConjectures.Skein.ThickGraph
