import Canon.Bridge.Proofs.Manifold3.TwoSided
import Canon.Lemmas.Links.Manifold3.DualSurface
import Canon.Manifold3.Incompressible
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.Chambers.MirrorLeast

/-!
# Mirror surfaces and dual surfaces

Let the fundamental group of a 3-manifold act on a graph. A surface is dual to the action,
`Published.Manifold3.IsDualSurface`, when an equivariant map from the universal cover to the graph
crosses the midpoints of the edges exactly over the surface. A mirror surface,
`LowDimensionalTopology.Chambers.MirrorSurface`, has labels by vertices off the surface and by edges on it.
The two agree when the labels change across the surface, as they do when it has least measure. The
mirror surface is smooth and π₁-injective and has no sphere, and its labels over the boundary of
the manifold lie in given sets. In general the labels may be the same on both sides of a mirror
surface, which then need not be dual to the action.

## Main definitions

* `Published.Links.MirrorSurface.actionHom`: an action on a graph as a homomorphism.
* `Published.Links.MirrorSurface.IsCrossed`: the labels change across the surface.

## Main results

* `Published.Links.MirrorSurface.exists_isCrossed_iff_isDualSurface`: the surfaces of crossed
  mirror surfaces without a condition over the boundary.
* `Published.Links.MirrorSurface.exists_isCrossed_iff`: those with a condition over the boundary.
* `Published.Links.MirrorSurface.exists_isDualSurface`: mirror surfaces of least measure are dual
  to the action.
-/

open Filter Topology Set
open scoped Manifold ContDiff unitInterval
open Canon (Labelling Piece TwoSidedCut manifoldBoundary IsSmoothTwoSidedSurface)
open Path.Homotopic.Quotient renaming mk → qmk
open LowDimensionalTopology.Chambers
open Published.Manifold3

noncomputable section

namespace Published.Links.MirrorSurface

section Cover

variable {M : Type*} [TopologicalSpace M] {x₀ : M}

/-- In the universal cover of a connected manifold the neighbourhoods of a point are given by
short paths from its image. -/
theorem hasBasis_nhds [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (z : UniversalCover M x₀) :
    (𝓝 z).HasBasis (fun O : Set M => IsOpen O ∧ z.proj ∈ O)
      fun O => UniversalCover.basicSet O z.2 := by
  have := hM.pathConnectedSpace
  have := hM.locallyPathConnectedSpace
  refine ⟨fun N => ⟨fun hN => ?_, fun ⟨O, ⟨hO, hzO⟩, hON⟩ => ?_⟩⟩
  · obtain ⟨t, htN, ht, hzt⟩ := mem_nhds_iff.1 hN
    suffices h : ∀ z ∈ t, ∃ O : Set M, (IsOpen O ∧ z.proj ∈ O) ∧
        UniversalCover.basicSet O z.2 ⊆ t by
      obtain ⟨O, hO, h⟩ := h z hzt
      exact ⟨O, hO, h.trans htN⟩
    clear hzt htN
    induction ht with
    | basic s hs =>
      obtain ⟨U, y, c, hU, hy, rfl⟩ := hs
      rintro z ⟨η, hη, hz⟩
      refine ⟨U, ⟨hU.1, show z.1 ∈ U by simpa using hη 1⟩, ?_⟩
      rintro w ⟨ζ, hζ, hw⟩
      refine ⟨η.trans ζ, fun t => ?_, ?_⟩
      · have ht : η.trans ζ t ∈ range (η.trans ζ) := mem_range_self t
        rw [Path.trans_range] at ht
        rcases ht with ⟨s, hs⟩ | ⟨s, hs⟩
        exacts [hs ▸ hη s, hs ▸ hζ s]
      · rw [hw, hz, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.trans_assoc]
    | univ => exact fun z _ => ⟨univ, ⟨isOpen_univ, mem_univ _⟩, subset_univ _⟩
    | inter s t _ _ ihs iht =>
      rintro z ⟨hs, ht⟩
      obtain ⟨O, hO, h⟩ := ihs z hs
      obtain ⟨O', hO', h'⟩ := iht z ht
      exact ⟨O ∩ O', ⟨hO.1.inter hO'.1, hO.2, hO'.2⟩, fun w ⟨η, hη, hw⟩ =>
        ⟨h ⟨η, fun t => (hη t).1, hw⟩, h' ⟨η, fun t => (hη t).2, hw⟩⟩⟩
    | sUnion S _ ih =>
      rintro z ⟨s, hs, hz⟩
      obtain ⟨O, hO, h⟩ := ih s hs z hz
      exact ⟨O, hO, h.trans (subset_sUnion_of_mem hs)⟩
  · obtain ⟨V, hV, hzV, hVO, hVpc, hVsc⟩ :=
      hM.semilocallySimplyConnected.exists_isOpen_isPathConnected (hO.mem_nhds hzO)
    have hVn : UniversalCover.basicSet V z.2 ∈ 𝓝 z :=
      IsOpen.mem_nhds (TopologicalSpace.isOpen_generateFrom_of_mem ⟨V, z.1, z.2,
        UniversalCover.isBasicOpen_of_isRelSimplyConnected hV hVpc hVsc, hzV, rfl⟩)
        ⟨Path.refl _, fun _ => hzV, (Path.Homotopic.Quotient.trans_refl _).symm⟩
    exact mem_of_superset hVn fun w ⟨η, hη, hw⟩ => hON ⟨η, fun t => hVO (hη t), hw⟩

/-- A property holds near a point of the universal cover when it holds after short paths. -/
theorem eventually_nhds_iff [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) {x : M}
    {p : Path.Homotopic.Quotient x₀ x} {P : UniversalCover M x₀ → Prop} :
    (∀ᶠ w in 𝓝 (⟨x, p⟩ : UniversalCover M x₀), P w) ↔ ∃ O : Set M, IsOpen O ∧ x ∈ O ∧
      ∀ (y : M) (η : Path x y), (∀ t, η t ∈ O) → P ⟨y, p.trans (qmk η)⟩ := by
  refine (hasBasis_nhds hM _).eventually_iff.trans (exists_congr fun O => and_assoc.trans
    (and_congr_right fun _ => and_congr_right fun _ => ⟨fun h y η hη => h ⟨η, hη, rfl⟩, ?_⟩))
  rintro h ⟨y, q⟩ ⟨η, hη, hq⟩
  exact (congrArg (fun q => P ⟨y, q⟩) hq).mpr (h y η hη)

/-- A property holds arbitrarily near a point of the universal cover when it holds after some
short path, however short. -/
theorem frequently_nhds_iff [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M) {x : M}
    {p : Path.Homotopic.Quotient x₀ x} {P : UniversalCover M x₀ → Prop} :
    (∃ᶠ w in 𝓝 (⟨x, p⟩ : UniversalCover M x₀), P w) ↔ ∀ O : Set M, IsOpen O → x ∈ O →
      ∃ (y : M) (η : Path x y), (∀ t, η t ∈ O) ∧ P ⟨y, p.trans (qmk η)⟩ := by
  rw [Filter.Frequently, eventually_nhds_iff hM]
  push Not
  rfl

end Cover

section Action

variable {M : Type*} [TopologicalSpace M] {x₀ : M} {V : Type*}

/-- The automorphisms of a graph by which the fundamental group acts on it. Loops are multiplied
in the order in which they are run through, so that the automorphism of a loop is the action of
its inverse. -/
def actionHom [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}
    (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) :
    FundamentalGroup.Concat M x₀ →* (T ≃g T) where
  toFun g := ⟨MulAction.toPerm g.unop⁻¹, fun {u v} =>
    ⟨fun h => by simpa using hT g.unop h, fun h => hT g.unop⁻¹ h⟩⟩
  map_one' := by
    ext v
    show (1 : FundamentalGroup M x₀)⁻¹ • v = v
    rw [inv_one, one_smul]
  map_mul' g h := by
    ext v
    show (h.unop * g.unop)⁻¹ • v = g.unop⁻¹ • h.unop⁻¹ • v
    rw [mul_inv_rev, mul_smul]

/-- A loop acts through its inverse. -/
@[simp] theorem actionHom_apply [MulAction (FundamentalGroup M x₀) V] {T : SimpleGraph V}
    (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (g : FundamentalGroup.Concat M x₀) (v : V) : actionHom hT g v = g.unop⁻¹ • v :=
  rfl

/-- Every homomorphism to the automorphisms of a graph comes from an action. -/
theorem exists_actionHom_eq {T : SimpleGraph V} (ρ : FundamentalGroup.Concat M x₀ →* (T ≃g T)) :
    ∃ (_ : MulAction (FundamentalGroup M x₀) V)
      (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T), actionHom hT = ρ := by
  let _ : MulAction (FundamentalGroup M x₀) V :=
    { smul := fun g v => ρ (MulOpposite.op g⁻¹) v
      one_smul := fun v => by
        show ρ (MulOpposite.op 1⁻¹) v = v
        rw [inv_one, MulOpposite.op_one, map_one]
        rfl
      mul_smul := fun g h v => by
        show ρ (MulOpposite.op (g * h)⁻¹) v = ρ (MulOpposite.op g⁻¹) (ρ (MulOpposite.op h⁻¹) v)
        rw [mul_inv_rev, MulOpposite.op_mul, map_mul]
        rfl }
  refine ⟨inferInstance, fun g u v h => (ρ (MulOpposite.op g⁻¹)).map_rel_iff.2 h, ?_⟩
  ext g v
  show ρ (MulOpposite.op g.unop⁻¹⁻¹) v = ρ g v
  rw [inv_inv, MulOpposite.op_unop]

end Action

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {x₀ : M} {V : Type*} [MulAction (FundamentalGroup M x₀) V]
  {T : SimpleGraph V} {B : BoundarySets x₀ V}

/-- The labels change across the surface: both ends of the edge of a point of the surface are
labels of points that short paths lead to. -/
def IsCrossed (X : MirrorSurface T B) : Prop :=
  ∀ y (hy : y ∈ X.surface) p (O : Set M), IsOpen O → y ∈ O →
    ∀ v ∈ s((X.edge.toFun y hy p).1, (X.edge.toFun y hy p).2),
      ∃ (x : M) (hx : x ∈ X.surfaceᶜ) (η : Path y x), (∀ t, η t ∈ O) ∧
        X.label.toFun x hx (p.trans (qmk η)) = v

open Classical in
/-- The labels of a mirror surface as a function on the universal cover. -/
def coverLabel (X : MirrorSurface T B) (z : UniversalCover M x₀) : V :=
  if h : z.proj ∈ X.surface then (X.edge.toFun z.proj h z.2).1 else X.label.toFun z.proj h z.2

/-- Off the surface the function is the label of the path class. -/
theorem coverLabel_of_notMem (X : MirrorSurface T B) {x : M} (hx : x ∉ X.surface)
    (p : Path.Homotopic.Quotient x₀ x) : coverLabel X ⟨x, p⟩ = X.label.toFun x hx p :=
  dif_neg hx

/-- The labels of a crossed mirror surface, `LowDimensionalTopology.Chambers.MirrorSurface`, are a dual
labelling, `Published.Manifold3.IsDualLabelling`. -/
theorem IsCrossed.isDualLabelling [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {X : MirrorSurface T B}
    (hX : IsCrossed X) : IsDualLabelling T (actionHom hT) X.surface (coverLabel X) where
  map_loopTrans g := fun ⟨x, p⟩ hx => (coverLabel_of_notMem X hx _).trans
    ((X.label.map_loop x hx g.unop p).trans
      (congrArg (g.unop⁻¹ • ·) (coverLabel_of_notMem X hx p).symm))
  eventually_eq := fun ⟨x, p⟩ hx => (eventually_nhds_iff hM).2
    ⟨X.surfaceᶜ, X.isSurface.1.isOpen_compl, hx, fun y η hη =>
      have hy : y ∉ X.surface := η.target ▸ hη 1
      (coverLabel_of_notMem X hy _).trans ((X.label.map_path x y hx hy p η hη).trans
        (coverLabel_of_notMem X hx p).symm)⟩
  exists_edge := fun ⟨x, p⟩ hx => by
    refine ⟨s((X.edge.toFun x hx p).1, (X.edge.toFun x hx p).2), X.edge_adj x hx p,
      (eventually_nhds_iff hM).2 ?_,
      fun v hv => (frequently_nhds_iff hM).2 fun O hO hxO => ?_⟩
    · obtain ⟨O, hO, hxO, hnear⟩ := X.near x hx p
      exact ⟨O, hO, hxO, fun y η hη hy => Sym2.mem_iff.2 ((hnear y hy η hη).imp
        (coverLabel_of_notMem X hy _).trans (coverLabel_of_notMem X hy _).trans)⟩
    · obtain ⟨y, hy, η, hη, h⟩ := hX x hx p O hO hxO v hv
      exact ⟨y, η, hη, hy, (coverLabel_of_notMem X hy _).trans h⟩

/-- A smooth two-sided surface in a compact manifold is collared, and the collar lies in the
boundary of the manifold exactly over the boundary of the surface. -/
theorem exists_cut [T2Space M] [CompactSpace M] {S : Set M} (hS : IsSmoothTwoSidedSurface S) :
    ∃ C : TwoSidedCut M, C.surface = S ∧ ∀ (s : C.surface) (t : ℝ),
      C.collar (s, t) ∈ manifoldBoundary 3 M ↔ (s : M) ∈ manifoldBoundary 3 M := by
  obtain ⟨hcl, U, f, hU, hf, hSf, hreg⟩ := hS
  obtain ⟨-, -, c, -, hc, -, -, -, -, hmid, hcb⟩ :=
    IsSmoothTwoSidedSurface.exists_productNeighbourhood hcl hU hf hSf hreg
  let e : ℝ ≃ₜ Ioo (-1 : ℝ) 1 := (orderIsoIooNegOneOne ℝ).toHomeomorph
  have he : e 0 = ⟨0, by simp⟩ := Subtype.ext <| by
    show ((orderIsoIooNegOneOne ℝ) 0 : ℝ) = 0
    simp [orderIsoIooNegOneOne, codRestrict]
  refine ⟨⟨S, fun z => c (z.1, e z.2), hcl.isCompact,
    hc.comp ((Homeomorph.refl _).prodCongr e).isOpenEmbedding, fun s => ?_⟩, rfl, fun s t => ?_⟩
  · simp only [he]
    exact hmid s
  · rw [Canon.manifoldBoundary_eq_boundary]
    exact hcb s (e t)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [MulAction (FundamentalGroup M x₀) V] in
/-- Next to a collared surface the label of a point is the label of one of the two sides. -/
theorem label_eq_side (C : TwoSidedCut M) {act : FundamentalGroup M x₀ → V → V}
    (L : Labelling act C.surfaceᶜ) {x y : M} (hx : x ∈ C.surface) (hy : y ∈ C.surfaceᶜ)
    (p : Path.Homotopic.Quotient x₀ x) (η : Path x y) (hη : ∀ t, η t ∈ range C.collar) :
    L.toFun y hy (p.trans (qmk η)) = Piece.lift L (C.minus (Piece.of hx p)) ∨
      L.toFun y hy (p.trans (qmk η)) = Piece.lift L (C.plus (Piece.of hx p)) := by
  have hx' := C.surface_subset_range hx
  obtain ⟨⟨s, t⟩, rfl⟩ : y ∈ range C.collar := η.target ▸ hη 1
  have ht : t ≠ 0 := fun h => hy (C.collar_mem_surface_iff.2 h)
  have h : C.edgeAt (p.trans (qmk η)) = Piece.of hx p := by
    rw [← C.collarLabelling_collar, C.collarLabelling.map_path x _ hx' _ p η hη]
    exact C.edgeAt_of_mem (C.isOpenEmbedding.injective ((C.collar_coord ⟨x, hx'⟩).trans
      (C.collar_zero ⟨x, hx⟩).symm)) _ p
  rw [← h]
  rcases lt_or_gt_of_ne ht with h | h
  · exact .inl (congrArg (Piece.lift L) (C.side_edgeAt _ ht (by linarith) _).symm)
  · exact .inr (congrArg (Piece.lift L) (C.side_edgeAt _ ht (by linarith) _).symm)

/-- A dual labelling of the universal cover labels the path classes that end off the surface. -/
def labelOfCover [ConnectedSpace M] (hM : TopManifold.IsTopologicalManifold 3 M)
    {hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T} {S : Set M}
    {f : UniversalCover M x₀ → V} (hf : IsDualLabelling T (actionHom hT) S f) :
    Labelling (fun (g : FundamentalGroup M x₀) (v : V) => g • v) Sᶜ where
  toFun x _ p := f ⟨x, p⟩
  map_loop x hx g p := hf.map_loopTrans (MulOpposite.op g) ⟨x, p⟩ hx
  map_path x y _ _ p η hη := by
    obtain ⟨Γ, hΓ, h0, h1⟩ := exists_lift hM p η
    have h := label_eq_of_path hf Γ fun t => hΓ t ▸ hη t
    rwa [h0, h1] at h

/-- A smooth surface with a dual labelling that has labels in the given sets over the boundary
is a mirror surface that is crossed. -/
theorem exists_isCrossed [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hM : TopManifold.IsTopologicalManifold 3 M)
    {hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T} {S : Set M}
    (hS : IsSmoothTwoSidedSurface S) (hinj : _root_.Manifold3.IsPi1Injective S)
    (hsphere : ∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {f : UniversalCover M x₀ → V} (hf : IsDualLabelling T (actionHom hT) S f)
    (hB : ∀ x ∉ S, ∀ (hb : x ∈ manifoldBoundary 3 M) p, f ⟨x, p⟩ ∈ B.toFun x hb p) :
    ∃ X : MirrorSurface T B, X.surface = S ∧ IsCrossed X := by
  obtain ⟨C, rfl, hC⟩ := exists_cut hS
  let L := labelOfCover hM hf
  have hopen : IsOpen (range C.collar) := C.isOpenEmbedding.isOpen_range
  -- the labels of the two sides are the ends of the edge
  have hedge : ∀ x (hx : x ∈ C.surface) p,
      s(Piece.lift L (C.minus (Piece.of hx p)), Piece.lift L (C.plus (Piece.of hx p))) ∈
        T.edgeSet ∧ ∀ v ∈ s(Piece.lift L (C.minus (Piece.of hx p)),
          Piece.lift L (C.plus (Piece.of hx p))), ∃ᶠ z in 𝓝 (⟨x, p⟩ : UniversalCover M x₀),
            z.proj ∉ C.surface ∧ f z = v := fun x hx p => by
    obtain ⟨e, he, -, hfr⟩ := hf.exists_edge ⟨x, p⟩ hx
    have h1 : ∀ v ∈ e, v = Piece.lift L (C.minus (Piece.of hx p)) ∨
        v = Piece.lift L (C.plus (Piece.of hx p)) := fun v hv => by
      obtain ⟨y, η, hη, hy, rfl⟩ :=
        (frequently_nhds_iff hM).1 (hfr v hv) _ hopen (C.surface_subset_range hx)
      exact label_eq_side C L hx hy p η hη
    suffices h : e = s(Piece.lift L (C.minus (Piece.of hx p)),
        Piece.lift L (C.plus (Piece.of hx p))) from h ▸ ⟨he, hfr⟩
    induction e using Sym2.ind with
    | _ v w =>
      have hvw : v ≠ w := (SimpleGraph.mem_edgeSet T |>.1 he).ne
      rcases h1 v (Sym2.mem_mk_left v w) with rfl | rfl <;>
        rcases h1 w (Sym2.mem_mk_right _ w) with rfl | rfl
      exacts [absurd rfl hvw, rfl, Sym2.eq_swap, absurd rfl hvw]
  -- over the boundary they lie in the sets
  have hmem : ∀ {a : ℝ} (ha : a ≠ 0) x (hx : x ∈ C.surface) (hb : x ∈ manifoldBoundary 3 M) p,
      Piece.lift L (C.side ha (Piece.of hx p)) ∈ B.toFun x hb p := fun {a} ha x hx hb p => by
    rw [C.side_of ha hx p, Piece.lift_of, C.out_eq, ← B.map_path x _ hb ((hC ⟨x, hx⟩ a).2 hb) p
      ((C.fibrePath ⟨x, hx⟩ 0 a).cast (C.collar_zero ⟨x, hx⟩).symm rfl)
      fun t => (hC ⟨x, hx⟩ _).2 hb]
    exact hB _ (fun h => ha (C.collar_mem_surface_iff.1 h)) _ _
  refine ⟨{
    surface := C.surface
    isSurface := hS
    isPi1Injective := hinj
    noSphere := hsphere
    label := L
    edge := (C.endsLabelling x₀).mapLabel (Prod.map (Piece.lift L) (Piece.lift L))
      fun g v => Prod.ext (Piece.lift_smul L g v.1) (Piece.lift_smul L g v.2)
    edge_adj := fun x hx p => (hedge x hx p).1
    near := fun y hy p => ⟨range C.collar, hopen, C.surface_subset_range hy, fun x hx η hη =>
      label_eq_side C L hy hx p η hη⟩
    label_mem := fun x hx hb p => hB x hx hb p
    edge_mem := fun x hx hb p =>
      ⟨hmem (neg_ne_zero.2 one_ne_zero) x hx hb p, hmem one_ne_zero x hx hb p⟩ }, rfl, ?_⟩
  intro y hy p O hO hyO v hv
  obtain ⟨x, η, hη, hx, h⟩ := (frequently_nhds_iff hM).1 ((hedge y hy p).2 v hv) O hO hyO
  exact ⟨x, hx, η, hη, h⟩

variable [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
variable (M) in
/-- A compact smooth 3-manifold is a topological 3-manifold. -/
theorem isTopologicalManifold : TopManifold.IsTopologicalManifold 3 M :=
  have := (𝓡∂ 3).secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  .of_chartedSpace

omit [T2Space M] [CompactSpace M] in
/-- A mirror surface is crossed when the regions on the two sides of each wall have different
labels. -/
theorem isCrossed_of_regionLabel_ne {X : MirrorSurface T B} (C : TwoSidedCut M)
    (hC : C.surface = X.surface) (h : ∀ e : Piece x₀ C.surface,
      X.regionLabel C hC (C.minus e) ≠ X.regionLabel C hC (C.plus e)) : IsCrossed X := by
  intro y hy p O hO hyO v hv
  have hy' : y ∈ C.surface := hC ▸ hy
  -- the end of the edge is the label of a side
  obtain ⟨a, ha, rfl⟩ : ∃ (a : ℝ) (ha : a ≠ 0),
      X.regionLabel C hC (C.side ha (Piece.of hy' p)) = v := by
    have h0 := h (Piece.of hy' p)
    have h1 := X.regionLabel_side_mem C hC (neg_ne_zero.2 one_ne_zero) hy' p
    have h2 := X.regionLabel_side_mem C hC one_ne_zero hy' p
    simp only [TwoSidedCut.minus, TwoSidedCut.plus] at h0
    rcases Sym2.mem_iff.1 hv with rfl | rfl <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    exacts [absurd (h1.trans h2.symm) h0, ⟨_, _, h1⟩, ⟨_, _, h2⟩, absurd (h1.trans h2.symm) h0,
      absurd (h1.trans h2.symm) h0, ⟨_, _, h2⟩, ⟨_, _, h1⟩, absurd (h1.trans h2.symm) h0]
  -- a point near the surface on this side
  have hline : Continuous fun t : ℝ => C.collar (⟨y, hy'⟩, t) :=
    C.isOpenEmbedding.continuous.comp (continuous_const.prodMk continuous_id)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hO.preimage hline) 0
    (show C.collar (⟨y, hy'⟩, 0) ∈ O by rw [C.collar_zero]; exact hyO)
  obtain ⟨t, ht, hat, htr⟩ : ∃ t : ℝ, t ≠ 0 ∧ 0 < a * t ∧ |t| < r := by
    rcases lt_or_gt_of_ne ha with h | h
    · exact ⟨-(r / 2), by linarith, by nlinarith, by rw [abs_of_neg] <;> linarith⟩
    · exact ⟨r / 2, by linarith, by nlinarith, by rw [abs_of_pos] <;> linarith⟩
  have hx : C.collar (⟨y, hy'⟩, t) ∈ C.surfaceᶜ := fun h => ht (C.collar_mem_surface_iff.1 h)
  refine ⟨_, hC ▸ hx, (C.fibrePath ⟨y, hy'⟩ 0 t).cast (C.collar_zero ⟨y, hy'⟩).symm rfl,
    fun u => hball ?_, ?_⟩
  · rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, Path.segment_apply,
      AffineMap.lineMap_apply_ring', sub_zero, add_zero, abs_mul, abs_of_nonneg u.2.1]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg t) u.2.2) htr
  · rw [C.side_of_out ha ht hat ⟨y, hy'⟩ p, X.regionLabel_of, C.out_eq]

/-- A mirror surface of least measure is crossed. -/
theorem isCrossed_of_isLeast {X : MirrorSurface T B} (h : X.IsLeast) : IsCrossed X := by
  obtain ⟨C, hC, -⟩ := X.exists_cut
  exact isCrossed_of_regionLabel_ne C hC (h.regionLabel_ne C hC)

variable [ConnectedSpace M]

/-- The surface of a crossed mirror surface, `LowDimensionalTopology.Chambers.MirrorSurface`, is dual to the
action, `Published.Manifold3.IsDualSurface`. -/
theorem IsCrossed.isDualSurface (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    {X : MirrorSurface T B} (hX : IsCrossed X) : IsDualSurface T (actionHom hT) X.surface :=
  isDualSurface_iff_exists_isDualLabelling.2 ⟨isTopologicalManifold M,
    X.isSurface.isProperlyEmbeddedSurface.isProperSubmanifold, X.isSurface.isTwoSided.toManifold3,
    coverLabel X, hX.isDualLabelling (isTopologicalManifold M) hT⟩

/-- The surfaces of the crossed mirror surfaces, in the sense of
`LowDimensionalTopology.Chambers.MirrorSurface`, are the smooth π₁-injective surfaces without spheres that
have a dual labelling, as for `Published.Manifold3.IsDualSurface`, whose labels over the boundary
lie in the given sets. -/
theorem exists_isCrossed_iff (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    {S : Set M} : (∃ X : MirrorSurface T B, X.surface = S ∧ IsCrossed X) ↔
      IsSmoothTwoSidedSurface S ∧ _root_.Manifold3.IsPi1Injective S ∧
        (∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        ∃ f, IsDualLabelling T (actionHom hT) S f ∧
          ∀ x ∉ S, ∀ (hb : x ∈ manifoldBoundary 3 M) p, f ⟨x, p⟩ ∈ B.toFun x hb p := by
  refine ⟨?_, fun ⟨hS, hinj, hsphere, f, hf, hB⟩ =>
    exists_isCrossed (isTopologicalManifold M) hS hinj hsphere hf hB⟩
  rintro ⟨X, rfl, hX⟩
  exact ⟨X.isSurface, X.isPi1Injective, X.noSphere, coverLabel X,
    hX.isDualLabelling (isTopologicalManifold M) hT, fun x hx hb p =>
      (coverLabel_of_notMem X hx p).symm ▸ X.label_mem x hx hb p⟩

variable (x₀ V) in
/-- The sets of vertices that put no condition on the labels over the boundary. -/
def allVertices : BoundarySets x₀ V where
  toFun _ _ _ := univ
  map_loop _ _ g _ := (image_univ_of_surjective (MulAction.surjective g⁻¹)).symm
  map_path _ _ _ _ _ _ _ := rfl

/-- **Mirror surfaces and dual surfaces.** Without a condition over the boundary, the surfaces of
the crossed mirror surfaces, `LowDimensionalTopology.Chambers.MirrorSurface`, are the smooth π₁-injective
surfaces without spheres that are dual to the action, `Published.Manifold3.IsDualSurface`. -/
theorem exists_isCrossed_iff_isDualSurface
    (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T) {S : Set M} :
    (∃ X : MirrorSurface T (allVertices x₀ V), X.surface = S ∧ IsCrossed X) ↔
      IsSmoothTwoSidedSurface S ∧ _root_.Manifold3.IsPi1Injective S ∧
        (∀ x ∈ S, IsEmpty (connectedComponentIn S x ≃ₜ
          Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) ∧
        IsDualSurface T (actionHom hT) S := by
  refine ⟨?_, fun ⟨hS, hinj, hsphere, h⟩ => ?_⟩
  · rintro ⟨X, rfl, hX⟩
    exact ⟨X.isSurface, X.isPi1Injective, X.noSphere, hX.isDualSurface hT⟩
  · obtain ⟨hM, -, -, f, hf⟩ := isDualSurface_iff_exists_isDualLabelling.1 h
    exact exists_isCrossed hM hS hinj hsphere hf fun _ _ _ _ => mem_univ _

/-- If there is a mirror surface, `LowDimensionalTopology.Chambers.MirrorSurface`, then there is one of least
measure, and its surface is dual to the action, `Published.Manifold3.IsDualSurface`. -/
theorem exists_isDualSurface (hT : Canon.TreeSplitting.PreservesAdj (FundamentalGroup M x₀) T)
    (X : MirrorSurface T B) : ∃ X' : MirrorSurface T B, X'.IsLeast ∧ IsCrossed X' ∧
      IsDualSurface T (actionHom hT) X'.surface := by
  obtain ⟨X', h⟩ := X.exists_isLeast
  exact ⟨X', h, isCrossed_of_isLeast h, (isCrossed_of_isLeast h).isDualSurface hT⟩

end Surface

end Published.Links.MirrorSurface

end
