/-
Two lens corners bounding no defect have equal Dedekind sums.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.Copies
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.Proofs.DisjointPieces
import Canon.Lemmas.FurtherProofs.RationalSurgery.CassonGordon.Pairing.SquareEuclidean

/-!
# Equal Dedekind sums from a closed manifold with two corners

Let `ℤ/p` act on a closed oriented 4-manifold, freely away from two fixed points at which it has
the weights `(1, q)` and, after an automorphism of the group and a change of orientation,
`(1, q')`.  If both the signature and the invariant signature vanish, then `s(q, p) = s(q', p)`:
copies of the manifold are paired with two squares of Fermat surfaces.

## Main results

* `Knot.CassonGordon.dedekindSum_eq_of_corners`.
-/

open Set Function Topology Manifold FurtherProofs.RationalSurgery.Manifold AlgebraicTopology
  FurtherProofs.RationalSurgery.AlgebraicTopology LinearMap.BilinForm
  FurtherProofs.RationalSurgery.LinearMap.BilinForm
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.RationalSurgery.CassonGordon

open FurtherProofs.RationalSurgery

/-- The marked points with a smaller radius. -/
def CornerData.withRadius {Γ P ι : Type} [CommGroup Γ] [TopologicalSpace P] [MulAction Γ P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] (C : CornerData Γ P ι) {r : ℝ} (hr : 0 < r)
    (hle : r ≤ C.radius) : CornerData Γ P ι :=
  { C with
    radius := r
    radius_pos := hr
    closedBall_subset := fun q => (Metric.closedBall_subset_closedBall hle).trans
      (C.closedBall_subset q) }

/-- The form of the reversed orientation is the negative form. -/
theorem selfPairing_neg_orientation {P : Type} [TopologicalSpace P] [T2Space P] [CompactSpace P]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) P] [IsManifold (𝓡 4) 1 P]
    {o : Manifold.Orientation (𝓡 4) P}
    (hO : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt o z x)
    (hO' : IsOrientation fun (z : singularChain P 4) x => IsLocalCycleAt (-o) z x) :
    Oriented.selfPairing hO' (k := 2) rfl = -Oriented.selfPairing hO (k := 2) rfl := by
  have e : ∀ {O O' : singularChain P 4 → P → Prop} (h : IsOrientation O) (h' : IsOrientation O'),
      O = O' → Oriented.selfPairing h (k := 2) rfl = Oriented.selfPairing h' (k := 2) rfl := by
    rintro O _ h h' rfl
    rfl
  exact (e hO' (hO.reverse (by norm_num)) (isLocalCycleAt_neg o)).trans
    (Oriented.selfPairing_reverse hO _ rfl)

/-- A twist by a surjection keeps the invariant classes. -/
theorem fixedPart_twist {G : Type} [CommGroup G] [Fintype G] {α : G →* G} (hα : Surjective α)
    (P : Type) [TopologicalSpace P] [MulAction G P] [ContinuousConstSMul G P] (k : ℕ) :
    fixedPart (⊤ : Subgroup G) (cohomologyRep G (Twist α P) k) =
      fixedPart (⊤ : Subgroup G) (cohomologyRep G P k) := by
  have e : ∀ g : G, cohomologyRep G (Twist α P) k g = cohomologyRep G P k (α g) := fun g => by
    show singularCohomologyB.map ℚ ℚ k _ = singularCohomologyB.map ℚ ℚ k _
    congr 1
    refine ContinuousMap.ext fun x => ?_
    show HSMul.hSMul (α := G) (β := P) (α g⁻¹) x = HSMul.hSMul (α := G) (β := P) (α g)⁻¹ x
    rw [map_inv]
  ext z
  constructor
  · intro hz l
    obtain ⟨g, hg⟩ := hα (l : G)
    show cohomologyRep G P k (l : G) z = z
    rw [← hg, ← e]
    exact hz ⟨g, trivial⟩
  · intro hz l
    show cohomologyRep G (Twist α P) k (l : G) z = z
    rw [e]
    exact hz ⟨α l, trivial⟩

section Copies

variable {G : Type} [CommGroup G] {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) 1 X]
  [MulAction G X] (κ : Type) {o : Manifold.Orientation (𝓡 4) X}

/-- An oriented action keeps the orientation of the copies. -/
theorem preserves_smul_copies (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : X → X))
    (ho : ∀ g : G, o.Preserves o (g • · : X → X)) (g : G) :
    (Sheets.orientation fun _ : κ => o).Preserves (Sheets.orientation fun _ : κ => o)
      (g • · : Sheets κ X → Sheets κ X) := by
  intro x
  obtain ⟨k, y⟩ := x
  refine Orientation.PreservesAt.of_comp_right (Sheets.preserves_mk (fun _ : κ => o) k y) ?_
    ((Sheets.contMDiff_map id (hsm g)).mdifferentiableAt (by simp))
    ((Sheets.contMDiff_mk (n := 1) k).mdifferentiableAt one_ne_zero)
  exact Orientation.PreservesAt.comp (g := (Sheets.mk k : X → Sheets κ X)) (f := fun y : X => g • y)
    (Sheets.preserves_mk (fun _ : κ => o) k _) (ho g y)
    ((Sheets.contMDiff_mk (n := 1) k).mdifferentiableAt one_ne_zero)
    ((hsm g).mdifferentiableAt (by simp))

/-- Copies of a manifold without defect have no defect. -/
theorem signatureOn_copies_eq_zero [T2Space X] [CompactSpace X] [Fintype κ] [Fintype G]
    [ContinuousConstSMul G X] [Nonempty X]
    (hsm : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : X → X))
    (ho : ∀ g : G, o.Preserves o (g • · : X → X))
    (hO : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt o z x)
    (hA : IsOrientation fun (z : singularChain (Sheets κ X) 4) x =>
      IsLocalCycleAt (Sheets.orientation fun _ : κ => o) z x)
    (hsig : (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤ = 0)
    (hfix : (Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (fixedPart (⊤ : Subgroup G) (cohomologyRep G X 2)) = 0) :
    (Oriented.selfPairing hA (k := 2) rfl).signatureOn ⊤ = 0 ∧
      (Oriented.selfPairing hA (k := 2) rfl).signatureOn
        (fixedPart (⊤ : Subgroup G) (cohomologyRep G (Sheets κ X) 2)) = 0 := by
  classical
  obtain ⟨h1, h2⟩ := signatureOn_eq_sum_pieces hA (fun g : G =>
    mapsOrientation_smul_of_preserves g ((Sheets.contMDiff_map id (hsm g)).of_le (by simp))
      (preserves_smul_copies κ hsm ho g)) (by norm_num) (k := 2) rfl even_two
    (U := fun k : κ => range (Sheets.mk k : X → Sheets κ X))
    (fun k => (Sheets.isOpenEmbedding_mk k).isOpen_range)
    (fun k k' hne => disjoint_left.2 fun x ⟨y, hy⟩ ⟨y', hy'⟩ =>
      hne (congrArg Sheets.index (hy.trans hy'.symm)))
    (fun k g x ⟨y, hy⟩ => ⟨g • y, by rw [← hy]; rfl⟩)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨Sheets.index x, Sheets.proj x, rfl⟩)
  have hp := fun k => signatureOn_piece (G := G) hO hA
    (fun g => ⟨(hsm g).of_le (by simp), ho g⟩)
    (fun g => ⟨(Sheets.contMDiff_map id (hsm g)).of_le (by simp), preserves_smul_copies κ hsm ho g⟩)
    (Sheets.isOpenEmbedding_mk (N := X) k) (Sheets.contMDiff_mk (n := 1) k)
    (Sheets.preserves_mk (fun _ : κ => o) k) fun g y => rfl
  refine ⟨?_, ?_⟩
  · rw [h1]
    exact Finset.sum_eq_zero fun k _ => (hp k).1.trans hsig
  · rw [h2]
    exact Finset.sum_eq_zero fun k _ => (hp k).2.trans hfix

end Copies

end FurtherProofs.RationalSurgery.CassonGordon

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon

open _root_.Knot.CassonGordon
open FurtherProofs.RationalSurgery
open _root_.CassonGordon FurtherProofs.RationalSurgery.CassonGordon

variable {p : ℕ} [NeZero p] [Fact (1 < p)]

/-- Two squares, the action on the second twisted. -/
def SquarePair (p : ℕ) (b _b' : ZMod p) (_α : Multiplicative (ZMod p) →* Multiplicative (ZMod p)) :
    Type :=
  Sheets Bool (SquareSurface p b)

instance {b : ZMod p} : Nonempty (SquareSurface p b) := ⟨SquareSurface.cornerPoint 0 0⟩

namespace SquarePair

variable {b b' : ZMod p} {α : Multiplicative (ZMod p) →* Multiplicative (ZMod p)}

instance : TopologicalSpace (SquarePair p b b' α) :=
  inferInstanceAs (TopologicalSpace (Sheets Bool (SquareSurface p b)))

instance : T2Space (SquarePair p b b' α) :=
  inferInstanceAs (T2Space (Sheets Bool (SquareSurface p b)))

instance : CompactSpace (SquarePair p b b' α) :=
  inferInstanceAs (CompactSpace (Sheets Bool (SquareSurface p b)))

instance : ChartedSpace (EuclideanSpace ℝ (Fin 4)) (SquarePair p b b' α) :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 4)) (Sheets Bool (SquareSurface p b)))

instance : IsManifold (𝓡 4) ∞ (SquarePair p b b' α) :=
  inferInstanceAs (IsManifold (𝓡 4) ∞ (Sheets Bool (SquareSurface p b)))

instance : IsManifold (𝓡 4) 1 (SquarePair p b b' α) := IsManifold.of_le (n := ∞) (by simp)

/-- The point `x` of the copy `i`. -/
def mk (i : Bool) (x : SquareSurface p b) : SquarePair p b b' α := Sheets.mk i x

/-- The square of the weight `b'` on the same points. -/
def recast (x : SquareSurface p b) : SquareSurface p b' := x

/-- An element on the copy `i`. -/
def act (b b' : ZMod p) (α : Multiplicative (ZMod p) →* Multiplicative (ZMod p)) :
    Bool → Multiplicative (ZMod p) → SquareSurface p b → SquareSurface p b
  | true, g, x => g • x
  | false, g, x => recast (b' := b) (α g • recast (b' := b') x)

instance : MulAction (Multiplicative (ZMod p)) (SquarePair p b b' α) where
  smul g q := Sheets.mk (Sheets.index q) (act b b' α (Sheets.index q) g (Sheets.proj q))
  one_smul q := by
    obtain ⟨i, x⟩ := q
    refine congrArg (Sheets.mk i) ?_
    cases i
    · show recast (α 1 • recast (b' := b') x) = x
      rw [map_one, one_smul]
      rfl
    · exact one_smul _ x
  mul_smul g h q := by
    obtain ⟨i, x⟩ := q
    refine congrArg (Sheets.mk i) ?_
    cases i
    · show recast (α (g * h) • recast (b' := b') x) =
        recast (α g • recast (b' := b') (recast (b' := b) (α h • recast (b' := b') x)))
      rw [map_mul, mul_smul]
      rfl
    · exact mul_smul g h x

/-- The action is smooth on each copy. -/
theorem contMDiff_act (i : Bool) (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (act b b' α i g) := by
  cases i
  · exact SquareSurface.contMDiff_smul_euclidean (N := p) (b := b') (α g)
  · exact SquareSurface.contMDiff_smul_euclidean g

/-- The action keeps the orientation of each copy. -/
theorem preserves_act (i : Bool) (g : Multiplicative (ZMod p)) :
    (bif i then SquareSurface.realOrientation (N := p) (b := b)
      else -SquareSurface.realOrientation (N := p) (b := b)).Preserves
    (bif i then SquareSurface.realOrientation (N := p) (b := b)
      else -SquareSurface.realOrientation (N := p) (b := b)) (act b b' α i g) := by
  cases i
  · exact fun x => (SquareSurface.preserves_smul_realOrientation (N := p) (b := b') (α g) x).neg
  · exact SquareSurface.preserves_smul_realOrientation g

/-- The orientation, positive on the first copy. -/
def orientation : Manifold.Orientation (𝓡 4) (SquarePair p b b' α) :=
  Sheets.orientation (N := SquareSurface p b) fun i =>
    bif i then SquareSurface.realOrientation (N := p) (b := b)
    else -SquareSurface.realOrientation (N := p) (b := b)

/-- A copy carries its orientation. -/
theorem preserves_copy (i : Bool) :
    (bif i then SquareSurface.realOrientation (N := p) (b := b)
      else -SquareSurface.realOrientation (N := p) (b := b)).Preserves
    (orientation (b := b) (b' := b') (α := α))
    (mk (b := b) (b' := b') (α := α) i) :=
  Sheets.preserves_mk (N := SquareSurface p b) (fun j : Bool =>
    bif j then SquareSurface.realOrientation (N := p) (b := b)
    else -SquareSurface.realOrientation (N := p) (b := b)) i

/-- A copy is smooth. -/
theorem contMDiff_copy (i : Bool) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ (mk (b := b) (b' := b') (α := α) i) :=
  Sheets.contMDiff_mk (N := SquareSurface p b) i

/-- The action is smooth. -/
theorem contMDiff_smul (g : Multiplicative (ZMod p)) :
    ContMDiff (𝓡 4) (𝓡 4) ∞ fun q : SquarePair p b b' α => g • q := fun q => by
  have h : ContMDiffAt (𝓡 4) (𝓡 4) ∞
      (fun q' : SquarePair p b b' α =>
        (mk (Sheets.index q) (act b b' α (Sheets.index q) g (Sheets.proj q')) :
          SquarePair p b b' α)) q :=
    ((contMDiff_copy (b' := b') (α := α) (Sheets.index q)).comp ((contMDiff_act _ g).comp
      (Sheets.isLocalDiffeomorph_proj (ι := Bool) (N := SquareSurface p b) (n := ∞)
        (I := 𝓡 4)).contMDiff)) q
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [(Sheets.isOpen_index (N := SquareSurface p b) (Sheets.index q)).mem_nhds rfl]
    with q' hq'
  show Sheets.mk (Sheets.index q') _ = _
  rw [show Sheets.index q' = Sheets.index q from hq']
  rfl

instance : ContinuousConstSMul (Multiplicative (ZMod p)) (SquarePair p b b' α) :=
  ⟨fun g => (contMDiff_smul g).continuous⟩

/-- The action keeps the orientation. -/
theorem preserves_smul (g : Multiplicative (ZMod p)) :
    (orientation (b := b) (b' := b') (α := α)).Preserves orientation
      fun q : SquarePair p b b' α => g • q := by
  intro q
  obtain ⟨i, x⟩ := q
  refine Orientation.PreservesAt.of_comp_right (preserves_copy (b' := b') (α := α) i x) ?_
    ((contMDiff_smul g).mdifferentiableAt (by simp))
    ((contMDiff_copy i).mdifferentiableAt (by simp))
  exact Orientation.PreservesAt.comp (g := (mk i : SquareSurface p b → SquarePair p b b' α))
    (f := act b b' α i g) (preserves_copy i _) (preserves_act i g x)
    ((contMDiff_copy i).mdifferentiableAt (by simp))
    ((contMDiff_act i g).mdifferentiableAt (by simp))

/-- The marked points: the corners of both squares. -/
def corners (hb : IsUnit b) :
    CornerData (⊥ : Subgroup (Multiplicative (ZMod p))) (SquarePair p b b' α)
      ((ZMod p × ZMod p) × Bool) :=
  let C := (SquareSurface.cornerData hb).sheets Bool
  { chart := fun q => C.chart q.swap
    contMDiffOn_chart := fun q => C.contMDiffOn_chart q.swap
    contMDiffOn_symm := fun q => C.contMDiffOn_symm q.swap
    rot := 1
    centre := fun q => C.centre q.swap
    centre_mem := fun q => C.centre_mem q.swap
    chart_centre := fun q => C.chart_centre q.swap
    smul_mem := fun h q x hx => by
      rw [Subsingleton.elim h 1, one_smul]
      exact hx
    chart_smul := fun h q x hx => by
      rw [Subsingleton.elim h 1, one_smul]
      rfl
    disjoint := fun q q' hne => C.disjoint (Prod.swap_injective.ne hne)
    radius := C.radius
    radius_pos := C.radius_pos
    closedBall_subset := fun q => C.closedBall_subset q.swap
    free := fun h x _ _ => Subsingleton.elim h 1 }

/-- The weights at the corners. -/
def weights (b b' : ZMod p) (α : Multiplicative (ZMod p) →* Multiplicative (ZMod p)) :
    Bool → Multiplicative (ZMod p) →*
      (EuclideanSpace ℝ (Fin 4) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 4))
  | true => SquareSurface.cornerRot p b
  | false => (SquareSurface.cornerRot p b').comp α

/-- The action at the corners. -/
theorem isCornerAction (hb : IsUnit b) (hb' : IsUnit b') (hα : Injective α) :
    (corners (b' := b') (α := α) hb).IsCornerAction fun q => weights b b' α q.2 := by
  set C := (SquareSurface.cornerData (N := p) hb).sheets Bool
  have hsrc : ∀ (q : (ZMod p × ZMod p) × Bool) (i : Bool) (y : SquareSurface p b),
      Sheets.mk i y ∈ (C.chart q.swap).source ↔
        i = q.2 ∧ y ∈ (chartAt (EuclideanSpace ℝ (Fin 4))
          (SquareSurface.cornerPoint q.1.1 q.1.2 : SquareSurface p b)).source := fun q i y =>
    (SquareSurface.cornerData (N := p) hb).mem_source_sheetsChart Bool
  refine ⟨fun g q x hx => ?_, fun g q x hx => ?_, fun g x hx e => ?_⟩
  · obtain ⟨i, y⟩ := x
    obtain ⟨rfl, hy⟩ := (hsrc q i y).1 hx
    refine (hsrc q _ _).2 ⟨rfl, ?_⟩
    obtain ⟨q1, _ | _⟩ := q
    · exact SquareSurface.smul_mem_chartAt_source (b := b') (α g) q1.1 q1.2 hy
    · exact SquareSurface.smul_mem_chartAt_source g q1.1 q1.2 hy
  · obtain ⟨i, y⟩ := x
    obtain ⟨rfl, hy⟩ := (hsrc q i y).1 hx
    show (SquareSurface.cornerData (N := p) hb).sheetsChart Bool q.swap (Sheets.mk q.2 _) =
      weights b b' α q.2 g
        ((SquareSurface.cornerData (N := p) hb).sheetsChart Bool q.swap (Sheets.mk q.2 y))
    rw [show q.2 = q.swap.1 from rfl, CornerData.sheetsChart_mk, CornerData.sheetsChart_mk]
    obtain ⟨q1, _ | _⟩ := q
    · exact SquareSurface.chartAt_smul_euclidean (b := b') (α g) q1.1 q1.2 hy
    · exact SquareSurface.chartAt_smul_euclidean g q1.1 q1.2 hy
  · obtain ⟨i, y⟩ := x
    have e' : act b b' α i g y = y := congrArg Sheets.proj e
    by_contra hg
    cases i
    · obtain ⟨u, v, huv⟩ := SquareSurface.eq_cornerPoint_of_smul_eq (b := b') hb'
        (fun h => hg (hα (by rw [h, map_one]))) (show α g • recast (b' := b') y = recast y from e')
      exact hx ⟨((u, v), false), congrArg (Sheets.mk false) huv.symm⟩
    · obtain ⟨u, v, huv⟩ := SquareSurface.eq_cornerPoint_of_smul_eq hb hg e'
      exact hx ⟨((u, v), true), congrArg (Sheets.mk true) huv.symm⟩

/-- The signatures of the two squares. -/
theorem signatureOn_eq_squares (hα : Surjective α)
    [Fintype (⊤ : Subgroup (Multiplicative (ZMod p)))]
    (hB : IsOrientation fun (z : singularChain (SquarePair p b b' α) 4) x =>
      IsLocalCycleAt (orientation (b := b) (b' := b') (α := α)) z x) :
    (Oriented.selfPairing hB (k := 2) rfl).signatureOn ⊤ =
        (Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b))
            (k := 2) rfl).signatureOn ⊤ +
          -(Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
            (k := 2) rfl).signatureOn ⊤ ∧
      (Oriented.selfPairing hB (k := 2) rfl).signatureOn
          (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (SquarePair p b b' α) 2)) =
        (Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b))
            (k := 2) rfl).signatureOn
            (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (SquareSurface p b) 2)) +
          -(Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
            (k := 2) rfl).signatureOn
            (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) (SquareSurface p b') 2)) := by
  classical
  let G := Multiplicative (ZMod p)
  let B := SquarePair p b b' α
  have _ : IsManifold (𝓡 4) 1 B := IsManifold.of_le (n := ∞) (by simp)
  have hgB : ∀ g : G, ContMDiff (𝓡 4) (𝓡 4) 1 (g • · : B → B) ∧
      SquarePair.orientation.Preserves SquarePair.orientation (g • · : B → B) := fun g =>
    ⟨(SquarePair.contMDiff_smul g).of_le (by simp), SquarePair.preserves_smul g⟩
  obtain ⟨hB₁, hB₂⟩ := signatureOn_eq_sum_pieces hB (fun g : G =>
    mapsOrientation_smul_of_preserves g (hgB g).1 (hgB g).2) (by norm_num) (k := 2) rfl even_two
    (U := fun i : Bool => range (SquarePair.mk i : SquareSurface p b → B))
    (fun i => (Sheets.isOpenEmbedding_mk (N := SquareSurface p b) i).isOpen_range)
    (fun i i' hne => disjoint_left.2 fun x ⟨y, hy⟩ ⟨y', hy'⟩ =>
      hne (congrArg Sheets.index (hy.trans hy'.symm)))
    (fun i g x ⟨y, hy⟩ => ⟨SquarePair.act b b' α i g y, by rw [← hy]; rfl⟩)
    (eq_univ_of_forall fun x => mem_iUnion.2 ⟨Sheets.index x, Sheets.proj x, rfl⟩)
  have hpt := signatureOn_piece (G := G)
    (SquareSurface.isOrientation_realOrientation (N := p) (b := b)) hB
    (fun g => ⟨(SquareSurface.contMDiff_smul_euclidean g).of_le (by simp),
      SquareSurface.preserves_smul_realOrientation g⟩) hgB
    (f := (SquarePair.mk true : SquareSurface p b → B))
    (Sheets.isOpenEmbedding_mk (N := SquareSurface p b) true)
    ((SquarePair.contMDiff_copy (b := b) (b' := b') (α := α) true).of_le (by simp))
    (SquarePair.preserves_copy (b := b) (b' := b') (α := α) true) fun g y => rfl
  have hS' : IsOrientation fun (z : singularChain (Twist α (SquareSurface p b')) 4) x =>
      IsLocalCycleAt (-(show Manifold.Orientation (𝓡 4) (Twist α (SquareSurface p b')) from
        SquareSurface.realOrientation (N := p) (b := b'))) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  have hpf := signatureOn_piece (G := G) (P := Twist α (SquareSurface p b')) hS' hB
    (fun g => ⟨(SquareSurface.contMDiff_smul_euclidean (b := b') (α g)).of_le (by simp),
      fun x => (SquareSurface.preserves_smul_realOrientation (b := b') (α g) x).neg⟩) hgB
    (f := (SquarePair.mk false : SquareSurface p b → B))
    (Sheets.isOpenEmbedding_mk (N := SquareSurface p b) false)
    ((SquarePair.contMDiff_copy (b := b) (b' := b') (α := α) false).of_le (by simp))
    (SquarePair.preserves_copy (b := b) (b' := b') (α := α) false) fun g y => rfl
  have hneg : Oriented.selfPairing hS' (k := 2) rfl =
      -Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
        (k := 2) rfl :=
    selfPairing_neg_orientation (P := SquareSurface p b')
      (o := SquareSurface.realOrientation (N := p) (b := b')) _ hS'
  -- the twisted square, reversed, has the negative signatures of the square
  have hpf₁ : (Oriented.selfPairing hB (k := 2) rfl).signatureOn
      (classesIn (range (SquarePair.mk false : SquareSurface p b → B)) 2) =
      -(Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
        (k := 2) rfl).signatureOn ⊤ :=
    hpf.1.trans ((congrArg (fun F : LinearMap.BilinForm ℚ
      (singularCohomologyB ℚ (SquareSurface p b') ℚ 2) => F.signatureOn ⊤) hneg).trans
        (signatureOn_neg _ _))
  have hpf₂ : (Oriented.selfPairing hB (k := 2) rfl).signatureOn
      (classesIn (range (SquarePair.mk false : SquareSurface p b → B)) 2 ⊓
        fixedPart ⊤ (cohomologyRep G B 2)) =
      -(Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
        (k := 2) rfl).signatureOn (fixedPart ⊤ (cohomologyRep G (SquareSurface p b') 2)) :=
    hpf.2.trans ((congrArg₂ (fun (F : LinearMap.BilinForm ℚ
      (singularCohomologyB ℚ (SquareSurface p b') ℚ 2)) W => F.signatureOn W) hneg
        (fixedPart_twist hα (SquareSurface p b') 2)).trans (signatureOn_neg _ _))
  rw [Fintype.sum_bool] at hB₁ hB₂
  rw [hpt.1, hpf₁] at hB₁
  rw [hpt.2, hpf₂] at hB₂
  exact ⟨hB₁, hB₂⟩

omit [NeZero p] [Fact (1 < p)] in
/-- A chart on a copy of `X` keeps what the chart of `X` keeps. -/
theorem preservesAt_sheets {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) 1 X]
    {Γ ι : Type} [CommGroup Γ] [MulAction Γ X] (C : CornerData Γ X ι) (κ : Type)
    {o : κ → Manifold.Orientation (𝓡 4) X}
    {oE : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {i : ι}
    {k : κ} (h : (o k).PreservesAt oE (C.chart i) (C.centre i)) :
    (Sheets.orientation o).PreservesAt oE ((C.sheets κ).chart (k, i))
      ((C.sheets κ).centre (k, i)) := by
  have hAc : (Sheets.orientation o).PreservesAt (o k)
      (Sheets.proj : Sheets κ X → X) (Sheets.mk k (C.centre i)) :=
    Orientation.PreservesAt.of_comp_right (Sheets.preserves_mk o k _)
      (Orientation.preservesAt_id (o k) _)
      ((Sheets.isLocalDiffeomorph_proj (n := 1)).contMDiff.mdifferentiableAt one_ne_zero)
      ((Sheets.contMDiff_mk (n := 1) k).mdifferentiableAt one_ne_zero)
  exact (Orientation.PreservesAt.comp (g := C.chart i) (f := (Sheets.proj : Sheets κ X → X)) h hAc
      (((C.contMDiffOn_chart i).contMDiffAt ((C.chart i).open_source.mem_nhds
        (C.centre_mem i))).mdifferentiableAt (by simp))
      ((Sheets.isLocalDiffeomorph_proj (n := 1)).contMDiff.mdifferentiableAt
        one_ne_zero)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (((C.sheets κ).chart (k, i)).open_source.mem_nhds
        ((C.sheets κ).centre_mem (k, i))) fun y hy => (C.sheetsChart_eqOn κ (k, i) hy).symm)

/-- A chart at a corner of a copy keeps what the chart of the square keeps. -/
theorem preservesAt_copy_corner (hq : IsUnit b) (k : ZMod p × ZMod p) (i : Bool)
    {oE : Manifold.Orientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (h : (bif i then SquareSurface.realOrientation (N := p) (b := b)
        else -SquareSurface.realOrientation (N := p) (b := b)).PreservesAt oE
      ((SquareSurface.cornerData (N := p) hq).chart k)
      ((SquareSurface.cornerData (N := p) hq).centre k)) :
    (orientation (b := b) (b' := b') (α := α)).PreservesAt oE
      ((corners (b' := b') (α := α) hq).chart (k, i))
      ((corners (b' := b') (α := α) hq).centre (k, i)) := by
  exact preservesAt_sheets (X := SquareSurface p b) (SquareSurface.cornerData (N := p) hq) Bool
    (o := fun j : Bool => bif j then SquareSurface.realOrientation (N := p) (b := b)
      else -SquareSurface.realOrientation (N := p) (b := b)) (k := i) (i := k) h

/-- The orientations of the squares at their corners. -/
theorem preservesAt_corners (hq : IsUnit b) (k : ZMod p × ZMod p) :
    ∀ i : Bool, (orientation (b := b) (b' := b') (α := α)).PreservesAt
      (Orientation.ofModel (𝓡 4)
        (bif i then SquareSurface.coordOrientation else -SquareSurface.coordOrientation))
      ((corners (b' := b') (α := α) hq).chart (k, i))
      ((corners (b' := b') (α := α) hq).centre (k, i))
  | true => preservesAt_copy_corner hq k true (SquareSurface.preservesAt_corner k.1 k.2)
  | false => preservesAt_copy_corner hq k false (by
      rw [show (bif false then SquareSurface.coordOrientation else
          -SquareSurface.coordOrientation) = -SquareSurface.coordOrientation from rfl,
        ← Orientation.neg_ofModel]
      exact (SquareSurface.preservesAt_corner k.1 k.2).neg)

/-- At each pair of marked points the two orientations agree. -/
theorem exists_orientation_corners {X : Type} [TopologicalSpace X] [Nonempty X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) 1 X]
    {Γ : Type} [CommGroup Γ] [MulAction Γ X] (C : CornerData Γ X Bool)
    {o : Manifold.Orientation (𝓡 4) X} (hq : IsUnit b)
    (hot : o.PreservesAt (Orientation.ofModel (𝓡 4) SquareSurface.coordOrientation)
      (C.chart true) (C.centre true))
    (hof : o.PreservesAt (Orientation.ofModel (𝓡 4) (-SquareSurface.coordOrientation))
      (C.chart false) (C.centre false)) (k : ZMod p × ZMod p) (i : Bool) :
    ∃ oE : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 4))
        (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)))),
      (Sheets.orientation fun _ : ZMod p × ZMod p => o).PreservesAt (Orientation.ofModel (𝓡 4) oE)
          ((C.sheets (ZMod p × ZMod p)).chart (k, i))
          ((C.sheets (ZMod p × ZMod p)).centre (k, i)) ∧
        (orientation (b := b) (b' := b') (α := α)).PreservesAt (Orientation.ofModel (𝓡 4) oE)
          ((corners (b' := b') (α := α) hq).chart (k, i))
          ((corners (b' := b') (α := α) hq).centre (k, i)) := by
  exact match i with
  | true => ⟨_, preservesAt_sheets C (ZMod p × ZMod p) (o := fun _ => o) (k := k) hot,
      preservesAt_corners hq k true⟩
  | false => ⟨_, preservesAt_sheets C (ZMod p × ZMod p) (o := fun _ => o) (k := k) hof,
      preservesAt_corners hq k false⟩

end SquarePair

/-- **Equal Dedekind sums.**  A closed manifold without defect, free off a corner of weights
`(1, q)` and one of weights `(1, q')` twisted and reversed, forces `s(q, p) = s(q', p)`. -/
theorem dedekindSum_eq_of_corners {q q' : ℤ} (hq : IsUnit (q : ZMod p))
    (hq' : IsUnit (q' : ZMod p)) {α : Multiplicative (ZMod p) →* Multiplicative (ZMod p)}
    (hα : Bijective α) {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [IsManifold (𝓡 4) ∞ X] [IsManifold (𝓡 4) 1 X]
    [MulAction (Multiplicative (ZMod p)) X] [ContinuousConstSMul (Multiplicative (ZMod p)) X]
    {Γ : Type} [CommGroup Γ] [MulAction Γ X] (C : CornerData Γ X Bool)
    (hC : C.IsCornerAction
      (SquarePair.weights (q : ZMod p) (q' : ZMod p) α))
    (hsm : ∀ g : Multiplicative (ZMod p), ContMDiff (𝓡 4) (𝓡 4) ∞ (g • · : X → X))
    {o : Manifold.Orientation (𝓡 4) X}
    (ho : ∀ g : Multiplicative (ZMod p), o.Preserves o (g • · : X → X))
    (hot : o.PreservesAt (Orientation.ofModel (𝓡 4) SquareSurface.coordOrientation)
      (C.chart true) (C.centre true))
    (hof : o.PreservesAt (Orientation.ofModel (𝓡 4) (-SquareSurface.coordOrientation))
      (C.chart false) (C.centre false))
    (hO : IsOrientation fun (z : singularChain X 4) x => IsLocalCycleAt o z x)
    [Fintype (⊤ : Subgroup (Multiplicative (ZMod p)))]
    (hsig : (Oriented.selfPairing hO (k := 2) rfl).signatureOn ⊤ = 0)
    (hfix : (Oriented.selfPairing hO (k := 2) rfl).signatureOn
      (fixedPart ⊤ (cohomologyRep (Multiplicative (ZMod p)) X 2)) = 0) :
    dedekindSum q p = dedekindSum q' p := by
  classical
  let G := Multiplicative (ZMod p)
  set b : ZMod p := (q : ZMod p)
  set b' : ZMod p := (q' : ZMod p)
  have : Nonempty X := ⟨C.centre true⟩
  -- the copies of the manifold
  let κ := ZMod p × ZMod p
  let A := Sheets κ X
  have hA : IsOrientation fun (z : singularChain A 4) x =>
      IsLocalCycleAt (Sheets.orientation fun _ : κ => o) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  obtain ⟨hA₁, hA₂⟩ := signatureOn_copies_eq_zero κ hsm ho hO hA hsig hfix
  -- the two squares
  let B := SquarePair p b b' α
  have hB : IsOrientation fun (z : singularChain B 4) x =>
      IsLocalCycleAt (SquarePair.orientation (b := b) (b' := b') (α := α)) z x :=
    Manifold.isOrientation_isLocalCycleAt _ (by simp) (by norm_num)
      fun x => BoundarylessManifold.isInteriorPoint (I := 𝓡 4) (x := x)
  obtain ⟨hB₁, hB₂⟩ := SquarePair.signatureOn_eq_squares hα.2 hB
  obtain ⟨ε, hε, hval⟩ := SquareSurface.exists_sign_forall_realOrientation (N := p)
  -- the pairing
  let CA := C.sheets κ
  let CB := SquarePair.corners (b' := b') (α := α) hq
  let r := min CA.radius CB.radius
  have hr0 : 0 < r := lt_min CA.radius_pos CB.radius_pos
  have hkey := card_mul_signatureOn_fixedPart_sub_eq_of_pair (G := G) (P := A) (P₂ := B)
    (χ := (ZMod.toCircle (N := p)).toMonoidHom)
    (fun _ _ h => Multiplicative.toAdd.injective (ZMod.injective_toCircle h))
    (C₁ := CA.withRadius hr0 (min_le_left _ _)) (C₂ := CB.withRadius hr0 (min_le_right _ _)) rfl
    (R := fun x : κ × Bool => SquarePair.weights b b' α x.2)
    ⟨(CornerData.IsCornerAction.sheets C κ hC).smul_mem,
      (CornerData.IsCornerAction.sheets C κ hC).chart_smul,
      (CornerData.IsCornerAction.sheets C κ hC).free⟩
    ⟨(SquarePair.isCornerAction hq hq' hα.1).smul_mem,
      (SquarePair.isCornerAction hq hq' hα.1).chart_smul,
      (SquarePair.isCornerAction hq hq' hα.1).free⟩
    (fun g => Sheets.contMDiff_map id (hsm g)) SquarePair.contMDiff_smul
    (preserves_smul_copies κ hsm ho)
    SquarePair.preserves_smul (fun x => ?_) hA hB
  · rw [hA₁, hA₂, hB₁, hB₂, Fintype.card_multiplicative, ZMod.card] at hkey
    obtain ⟨h1, h2⟩ := hval q
    obtain ⟨h1', h2'⟩ := hval q'
    have hkey' := congrArg (Int.cast (R := ℚ)) hkey
    have e2 : ((q : ℤ) : ZMod p) = b := rfl
    push_cast at hkey'
    rw [h1, h1', h2] at hkey'
    rw [show ((Oriented.selfPairing (SquareSurface.isOrientation_realOrientation (N := p) (b := b'))
      (k := 2) rfl).signatureOn ⊤ : ℤ) = 0 from h2'] at hkey'
    have hp : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne p)
    have h3 : (4 * (ε : ℚ) * (p : ℚ) ^ 3) * (dedekindSum q p - dedekindSum q' p) = 0 := by
      linear_combination hkey'
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero four_ne_zero (Int.cast_ne_zero.2 (by omega)))
        (pow_ne_zero _ hp))
    · exact sub_eq_zero.1 h
  exact SquarePair.exists_orientation_corners C hq hot hof x.1 x.2

end FurtherProofs.RationalSurgery.Knot.CassonGordon
