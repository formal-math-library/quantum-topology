import Canon.Lemmas.ClassicalLanglands.IndScheme.ClosedEquality
import Canon.Lemmas.LanglandsSatake.Torus.IndProjective
import Canon.Lemmas.LanglandsSatake.Torus.LoopClassFunction
import Canon.Lemmas.LanglandsSatake.Torus.SectionPoint
import Canon.Lemmas.LanglandsStatement.SatakeTorus.FibreDivisor

/-!
# Closures of the strata of the Beilinson–Drinfeld Grassmannian of a torus over `X²`

The values of the section over `X²` through `a` and `b` at the pairs of different points of the
curve are the points of `Gr_{T,X²}` with `a` over the first and `b` over the second.  The image of
this section is closed, because the Grassmannian is ind-projective over `X²`.  So the closure of the
stratum adds just the points with `a + b` over two equal points of the curve.

## Main results

* `LanglandsSatake.mem_pairStratum_iff`: the points of a stratum.
* `LanglandsSatake.mem_closure_pairStratum_iff_eq`: the closure is the image of the section.
* `LanglandsSatake.mem_closure_pairStratum_iff`: its points.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Limits Topology
open AlgebraicGeometry.BeilinsonDrinfeld LanglandsStatement LanglandsSatake.Torus

namespace LanglandsSatake

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] {M : Type u} [AddCommGroup M] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom]

omit [IsSeparated X.hom] in
/-- Replacing the open set of a trivialisation by an equal one keeps the loop classes. -/
theorem exists_toClass_eq_pullbackOpen_of_eq {U U' : X.left.Opens} (hU : U' = U)
    (r : TrivialisedTorsor (torusScheme k M) (openInclusion U))
    (h : U' ≤ (𝟙 X : X ⟶ X).left ⁻¹ᵁ U) :
    ∃ r' : TrivialisedTorsor (torusScheme k M) (openInclusion U'),
      r'.toClass = r.toClass.pullbackOpen (𝟙 X) h ∧
        ∀ p y, HasLoopClassAt r p y → HasLoopClassAt r' p y := by
  subst hU
  exact ⟨r, (TrivialisedTorsor.Class.pullbackOpen_id _ h).symm, fun _ _ hy => hy⟩

/-- The fibre of the torsor of a value of a section is the fibre of the section. -/
theorem exists_fibreClass_sectionPoint {I : Type u} [Finite I]
    (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I)))))
    (z : algSpecObj (CommAlgCat.of k k) ⟶ power X I) {r}
    (hr : TrivialisedTorsor.toClass r = fibreClass s (algebraPoint k ≫ z)) :
    ∃ r', TrivialisedTorsor.toClass r' =
        fibreClass (Point.cls (sectionPoint s z)) (algebraPoint k) ∧
      ∀ p y, HasLoopClassAt r p y → HasLoopClassAt r' p y := by
  have hU : (lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ
        offGraphs (Point.x (sectionPoint s z)) =
      (lift (𝟙 X) (toUnit X ≫ algebraPoint k ≫ z)).left ⁻¹ᵁ offGraphs (𝟙 (power X I)) :=
    (congrArg (fun z => (lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ offGraphs z)
      (x_sectionPoint s z)).trans (preimage_offGraphs_algebraPoint z)
  obtain ⟨r', hr', hloop⟩ := exists_toClass_eq_pullbackOpen_of_eq hU r hU.le
  refine ⟨r', ?_, hloop⟩
  rw [hr', hr]
  refine (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).trans ?_
  refine Eq.trans ?_ (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen _ _ _ _ _).symm
  exact TrivialisedTorsor.Class.pullbackOpen_congr _
    ((Category.id_comp _).trans (slice_algebraPoint z).symm) _

/-- A class over the one point of the spectrum of the field is determined by its fibre there. -/
theorem ext_of_fibreClass_algebraPoint {I : Type u} [Finite I]
    {x : algSpecObj (CommAlgCat.of k k) ⟶ power X I}
    {c d : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x))}
    (h : fibreClass c (algebraPoint k) = fibreClass d (algebraPoint k)) : c = d := by
  let f := lift (𝟙 X) (toUnit X ≫ algebraPoint k)
  have hf : fst X (algSpecObj (CommAlgCat.of k k)) ≫ f = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [f]
    · rw [Category.assoc, lift_snd, Category.id_comp, ← cancel_mono (inv (algebraPoint k))]
      exact toUnit_unique _ _
  have hle : offGraphs x ≤ (fst X (algSpecObj (CommAlgCat.of k k))).left ⁻¹ᵁ
      (f.left ⁻¹ᵁ offGraphs x) := by
    intro y hy
    change (fst X (algSpecObj (CommAlgCat.of k k)) ≫ f).left y ∈ offGraphs x
    rw [hf]
    exact hy
  have key (c : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs x))) :
      (fibreClass c (algebraPoint k)).pullbackOpen (fst X (algSpecObj (CommAlgCat.of k k))) hle =
        c :=
    (TrivialisedTorsor.Class.pullbackOpen_pullbackOpen c _ _ _ _).trans
      ((TrivialisedTorsor.Class.pullbackOpen_congr _ hf _).trans
        (TrivialisedTorsor.Class.pullbackOpen_id _ le_rfl))
  rw [← key c, ← key d, h]

variable [IsAlgClosed k] [SmoothOfRelativeDimension 1 X.hom] [ConnectedSpace X.left]

/-- The curve is not covered by the points of a tuple. -/
theorem nonempty_preimage_offGraphs {I : Type u} [Finite I]
    (x : algSpecObj (CommAlgCat.of k k) ⟶ power X I) :
    Nonempty ((lift (𝟙 X) (toUnit X ≫ algebraPoint k)).left ⁻¹ᵁ offGraphs x : X.left.Opens) := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  rw [preimage_offGraphs_algebraPoint]
  exact nonempty_slice_offGraphs (algebraPoint k ≫ x)

variable [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The torsor of a point of the Grassmannian has one loop class at each point of the curve. -/
theorem eq_of_hasLoopClassAt {I : Type u} [Finite I]
    {y : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k)} {r r'}
    (hr : TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k))
    (hr' : TrivialisedTorsor.toClass r' = fibreClass (Point.cls y) (algebraPoint k))
    {p : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {g g' : TorusGrassmannianPoints k M}
    (h : HasLoopClassAt r p g) (h' : HasLoopClassAt r' p g') : g = g' := by
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := nonempty_preimage_offGraphs (Point.x y)
  exact ((hasLoopClassAt_iff_loopClass p hr g).1 h).symm.trans
    ((hasLoopClassAt_iff_loopClass p hr' g').1 h')

/-- Two points of the Grassmannian over the same pair of points of the curve are equal when their
torsors have the same loop classes at these two points. -/
theorem ext_of_hasLoopClassAt {y y' : PairPoint M X} (hx : Point.x y = Point.x y') {r r'}
    (hr : TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k))
    (hr' : TrivialisedTorsor.toClass r' = fibreClass (Point.cls y') (algebraPoint k))
    {g : Bool → TorusGrassmannianPoints k M} (h : ∀ i, HasLoopClassAt r (y.coordinate i) (g i))
    (h' : ∀ i, HasLoopClassAt r' (y'.coordinate i) (g i)) : y = y' := by
  obtain ⟨x, c⟩ := y
  obtain ⟨x', c'⟩ := y'
  obtain rfl : x = x' := hx
  have := ClassicalLanglands.CurveBridge.isIntegral_of_connectedSpace X.hom
  have := SmoothOfRelativeDimension.smooth (n := 1) X.hom
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have := nonempty_preimage_offGraphs x
  refine congrArg (Point.mk x)
    (ext_of_fibreClass_algebraPoint (class_ext_of_loopClass fun q hq => ?_))
  rw [preimage_offGraphs_algebraPoint,
    mem_preimage_slice_offGraphs_iff _ (IsLocalRing.closedPoint k)] at hq
  push Not at hq
  obtain ⟨i, hi⟩ := hq
  obtain rfl : q = coord (algebraPoint k ≫ x) i := LanglandsStatement.point_ext hi
  exact ((hasLoopClassAt_iff_loopClass _ hr _).1 (h i.down)).trans
    ((hasLoopClassAt_iff_loopClass _ hr' _).1 (h' i.down)).symm

variable {a b : TorusGrassmannianPoints k M}

/-- **The points of a stratum**: over two different points of the curve the torsor has `a` at the
first and `b` at the second. -/
theorem mem_pairStratum_iff {y : PairPoint M X} :
    y ∈ pairStratum a b ↔ y.coordinate false ≠ y.coordinate true ∧
      ∃ r, TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k) ∧
        HasLoopClassAt r (y.coordinate false) a ∧ HasLoopClassAt r (y.coordinate true) b := by
  refine and_congr_right fun hne => ?_
  have key {s} (hs : IsFusionSection a b s) : ∃ r, TrivialisedTorsor.toClass r =
      fibreClass (Point.cls (sectionPoint s (Point.x y))) (algebraPoint k) ∧
      HasLoopClassAt r (y.coordinate false) a ∧ HasLoopClassAt r (y.coordinate true) b := by
    obtain ⟨r, hr, ha, hb⟩ := hs (algebraPoint k ≫ Point.x y) hne
    obtain ⟨r', hr', hloop⟩ := exists_fibreClass_sectionPoint s (Point.x y) hr
    exact ⟨r', hr', hloop _ _ ha, hloop _ _ hb⟩
  refine ⟨fun ⟨s, hs, hy⟩ => ?_, fun ⟨r, hr, ha, hb⟩ => ?_⟩
  · have h := key hs
    rwa [show sectionPoint s (Point.x y) = y from hy] at h
  · obtain ⟨s, hs⟩ := exists_isFusionSection X a b
    obtain ⟨r', hr', ha', hb'⟩ := key hs
    refine ⟨s, hs, ext_of_hasLoopClassAt (y := sectionPoint s (Point.x y))
      (g := fun i => cond i b a) (x_sectionPoint s _) hr' hr (Bool.rec ?_ ?_) (Bool.rec ha hb)⟩
    · rw [coordinate_sectionPoint]
      exact ha'
    · rw [coordinate_sectionPoint]
      exact hb'

variable [CharZero k] [QuasiCompact X.hom]

/-- The values of a section over `X^I` are a closed set of points. -/
theorem isClosed_setOf_sectionPoint_eq {I : Type u} [Finite I]
    (s : TrivialisedTorsor.Class (torusScheme k M) (openInclusion (offGraphs (𝟙 (power X I))))) :
    IsClosed {y : (grassmannian X (torusScheme k M) I).obj (CommAlgCat.of k k) |
      sectionPoint s (Point.x y) = y} := by
  have : IsSeparated (power X I).hom := property_power_hom @IsSeparated ‹_› I
  let η : grassmannian X (torusScheme k M) I ⟶ grassmannian X (torusScheme k M) I :=
    { app := fun R => TypeCat.ofHom fun y => sectionPoint s (Point.x y)
      naturality := fun R S φ => by
        ext y
        exact (Point.map_map _ _ _).symm }
  obtain ⟨Z, hZ, hZ'⟩ :=
    (isIndProjectiveOnAlgebras_torus (M := M) (X := X) I).exists_isClosedSubfunctor_fixed η
  exact isClosed_zariskiTopologyPoints_iff.2 ⟨Z, hZ, hZ' _⟩

/-- **The closure of a stratum is the image of the section** through `a` and `b`. -/
theorem mem_closure_pairStratum_iff_eq
    {s : TrivialisedTorsor.Class (torusScheme k M)
      (openInclusion (offGraphs (𝟙 (power X (ULift.{u} Bool)))))}
    (hs : IsFusionSection a b s) {y : PairPoint M X} :
    y ∈ closure (pairStratum a b) ↔ sectionPoint s (Point.x y) = y := by
  refine ⟨fun hy => closure_minimal (fun y hy => ?_) (isClosed_setOf_sectionPoint_eq s) hy,
    fun hy => hy ▸ sectionPoint_mem_closure hs _⟩
  obtain ⟨hne, r, hr, ha, hb⟩ := mem_pairStratum_iff.1 hy
  obtain ⟨r₀, hr₀, ha₀, hb₀⟩ := hs (algebraPoint k ≫ Point.x y) hne
  obtain ⟨r', hr', hloop⟩ := exists_fibreClass_sectionPoint s (Point.x y) hr₀
  refine ext_of_hasLoopClassAt (g := fun i => cond i b a) (x_sectionPoint s _) hr' hr
    (Bool.rec ?_ ?_) (Bool.rec ha hb)
  · rw [coordinate_sectionPoint]
    exact hloop _ _ ha₀
  · rw [coordinate_sectionPoint]
    exact hloop _ _ hb₀

/-- **The points of the closure of a stratum**: those with `a` over the first and `b` over the
second of two different points of the curve, and those with `a + b` over two equal points. -/
theorem mem_closure_pairStratum_iff {y : PairPoint M X} :
    y ∈ closure (pairStratum a b) ↔
      ∃ r, TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k) ∧
        (y.coordinate false ≠ y.coordinate true →
          HasLoopClassAt r (y.coordinate false) a ∧ HasLoopClassAt r (y.coordinate true) b) ∧
        (y.coordinate false = y.coordinate true →
          HasLoopClassAt r (y.coordinate false) (a + b)) := by
  obtain ⟨s, hs, heq⟩ := exists_isFusionSection_add X a b
  by_cases hc : y.coordinate false = y.coordinate true
  · obtain ⟨r₀, hr₀, h₀⟩ := heq (algebraPoint k ≫ Point.x y) hc
    obtain ⟨r', hr', hloop⟩ := exists_fibreClass_sectionPoint s (Point.x y) hr₀
    rw [mem_closure_pairStratum_iff_eq hs]
    have h' (i : Bool) : HasLoopClassAt r' (y.coordinate i) (a + b) :=
      Bool.rec (hloop _ _ h₀) (hc ▸ hloop _ _ h₀) i
    refine ⟨fun hy => ?_, fun ⟨r, hr, _, h⟩ =>
      ext_of_hasLoopClassAt (g := fun _ => a + b) (x_sectionPoint s _) hr' hr (fun i => ?_)
        (Bool.rec (h hc) (hc ▸ h hc))⟩
    · have h'' : ∃ r, TrivialisedTorsor.toClass r =
          fibreClass (Point.cls (sectionPoint s (Point.x y))) (algebraPoint k) ∧
          HasLoopClassAt r (y.coordinate false) (a + b) := ⟨r', hr', h' false⟩
      rw [hy] at h''
      exact h''.imp fun r hr => ⟨hr.1, fun h => absurd hc h, fun _ => hr.2⟩
    · rw [coordinate_sectionPoint]
      exact h' i
  · refine Iff.trans ⟨fun hy => ?_, fun hy => subset_closure hy⟩ (mem_pairStratum_iff.trans ?_)
    · exact ⟨hc, s, hs, (mem_closure_pairStratum_iff_eq hs).1 hy⟩
    · exact ⟨fun ⟨_, r, hr, h⟩ => ⟨r, hr, fun _ => h, fun h' => absurd h' hc⟩,
        fun ⟨r, hr, h, _⟩ => ⟨hc, r, hr, h hc⟩⟩

/-- Over two different points of the curve the closures of the strata are the strata. -/
theorem mem_closure_pairStratum_iff_of_mem {a' b' : TorusGrassmannianPoints k M} {y : PairPoint M X}
    (hy : y ∈ pairStratum a b) : y ∈ closure (pairStratum a' b') ↔ a' = a ∧ b' = b := by
  refine ⟨fun h => ?_, fun h => h.1 ▸ h.2 ▸ subset_closure hy⟩
  obtain ⟨r, hr, h, -⟩ := mem_closure_pairStratum_iff.1 h
  obtain ⟨hne, r', hr', ha, hb⟩ := mem_pairStratum_iff.1 hy
  exact ⟨eq_of_hasLoopClassAt hr hr' (h hne).1 ha, eq_of_hasLoopClassAt hr hr' (h hne).2 hb⟩

/-- Over two equal points of the curve a point with `g` there is on the closure of the strata of all
pairs of sum `g`. -/
theorem mem_closure_pairStratum_iff_of_eq {y : PairPoint M X}
    (hy : y.coordinate false = y.coordinate true) {r}
    (hr : TrivialisedTorsor.toClass r = fibreClass (Point.cls y) (algebraPoint k))
    {g : TorusGrassmannianPoints k M} (hg : HasLoopClassAt r (y.coordinate false) g) :
    y ∈ closure (pairStratum a b) ↔ a + b = g := by
  rw [mem_closure_pairStratum_iff]
  refine ⟨fun ⟨r', hr', _, h⟩ => eq_of_hasLoopClassAt hr' hr (h hy) hg, ?_⟩
  rintro rfl
  exact ⟨r, hr, fun h => absurd hy h, fun _ => hg⟩

end LanglandsSatake

end
