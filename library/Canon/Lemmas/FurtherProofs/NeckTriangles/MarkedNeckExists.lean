/-
Long necks with marked points in the torus exist.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Stab.StabPathExists
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedData
import Canon.Lemmas.FurtherProofs.NeckTriangles.MarkedNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.SplitSum
import Canon.Lemmas.FurtherProofs.NeckTriangles.StructureFamilies

/-!
# Long necks with marked points exist

For a point of a surface, an open set of tuples and finitely many crossing tuples there are
constants and an open set about the crossing tuples such that, for every short parameter, there is
one operation that takes all nearly symmetric structures, paths and families of the surface to
those of a long neck with marked points in the torus.

## Main definitions and results

* `FurtherProofs.NeckTriangles.IsMarkedNeck`: the operation and its properties.
* `FurtherProofs.NeckTriangles.exists_isMarkedNeck`: it exists.
-/

open Set Metric Topology Filter SymmetricProductSpace HeegaardFloer

open scoped Manifold ContDiff NNReal

noncomputable section

namespace FurtherProofs.NeckTriangles

open FloerAnalysis FloerAnalysis.Stab PairBlend

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] [Nonempty X]
  {d : ℕ}

/-- The operation `E` takes the structures of the surface that are nearly symmetric for `V` and `g`
to those of a long neck with marked points in the torus, which are nearly symmetric for `W` with
the tuples near the marked points and for `g'`. -/
structure IsMarkedNeck (c₀ : BoundaryCoordinates X 1) (V : Set (SymmetricProductSpace X d))
    (g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p)
    (M G : Set X) {k : ℕ} (q : Fin k → ℂ) (R B : ℝ) (C : ℝ≥0)
    (O : Set (SymmetricProductSpace X d)) (ρ t : ℝ) (χ : AngleTorus → ℝ)
    (c : BoundaryCoordinates X 1) (β : ℂ → ℝ)
    (g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p)
    (Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (d + 1))
      (SymmetricProductSpace (ModelSurface c) (d + 1)))
    (W : Set (SymmetricProductSpace (ModelSurface c) (d + 1)))
    (E : (∀ x : SymmetricProductSpace X d,
        TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x) →
      ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
        TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + 1) → ℂ) y) : Prop
    extends IsNeckCoordinate c₀ B t c β, IsSplitMap c₀ c O (markDiscs q (2 * R)) t β Θ where
  /-- The metric is invariant. -/
  isInvariantI : IsInvariantI g'
  /-- It is that of the surface outside `‖ζ‖ ≤ 2 t ^ 20`. -/
  metric_eq : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
    g'.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x w) = g.inner x v w
  /-- It is flat on the torus, off the disc of radius two at the puncture. -/
  metric_new : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
    g'.inner (newMap c e) (planeDeriv (newMap c) e v) (planeDeriv (newMap c) e w) =
      AngleTorus.flatMetric.inner e v w
  /-- Areas are bounded by counts. -/
  area_le : HasAreaBound g' C
  /-- The open set is smaller than that of the split structures. -/
  subset : W ⊆ neckNearDiagonal c V
  /-- It holds the tuples with a point in the neck. -/
  neck_mem : ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1),
    (∃ a ∈ points y, a ∈ innerSide c c₀ (t ^ 5) ∧
      ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, newMap c e ≠ a) → y ∈ W
  /-- It is a datum for nearly symmetric structures when the larger one is. -/
  data : ∀ T, IsNearlySymmetricData SymmetricProductSpace.mk (modelMarked c M) T
      (neckNearDiagonal c V) g' →
    IsNearlySymmetricData SymmetricProductSpace.mk (modelMarked c M) T W g'
  /-- Nearly symmetric paths give nearly symmetric ones. -/
  path : ∀ J : ℝ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x,
    IsNearlySymmetricPathFor SymmetricProductSpace.mk V g J →
      IsNearlySymmetricPathFor SymmetricProductSpace.mk (W ∪ markedTuples c q (ρ / 2) (d + 1)) g'
        fun s => E (J s)
  /-- Smooth families give smooth ones. -/
  family : ∀ (s : Set ℂ) (F : ℂ → ∀ x : SymmetricProductSpace X d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x),
    (∀ z ∈ s, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F z) →
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin d → ℂ).tangent) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d) =>
        (⟨a.2.1, F a.1 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace X d))) (s ×ˢ univ) →
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (d + 1) → ℂ).tangent) 𝓘(ℝ, Fin (d + 1) → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (d + 1)) =>
        (⟨a.2.1, E (F a.1) a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin (d + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (d + 1)))) (s ×ˢ univ)
  /-- The structures are `i` where a point is in the open set about the basepoints. -/
  eq_I_guard : ∀ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (fun _ => J) →
    ∀ y : SymmetricProductSpace (ModelSurface c) (d + 1), (∃ a ∈ G, oldMap c a ∈ points y) →
      ∀ v : Fin (d + 1) → ℂ, E J y v = Complex.I • v
  /-- They are those of a long neck with marked points. -/
  isMarkedStructure : ∀ J, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g (fun _ => J) →
    IsMarkedStructure c₀ C χ O q R t c β g' Θ J (E J)

variable [CompactSpace X] {m : ℕ} {c₀ : BoundaryCoordinates X 1}
  {V : Set (SymmetricProductSpace X (m + 1))}
  {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : X => TangentSpace 𝓘(ℝ, ℂ) p}
  {M G : Set X} {k : ℕ} {q : Fin k → ℂ} {R : ℝ}

/-- The structure of a long neck with marked points has the properties of one. -/
theorem isMarkedStructure_stabPath {B t : ℝ} {K : ℝ≥0} {c : BoundaryCoordinates X 1} {β : ℂ → ℝ}
    (hC : IsNeckCoordinate c₀ B t c β) {χ κ κ₀ : AngleTorus → ℝ}
    {χ₃ : SymmetricProductSpace X m → ℝ} {K₃ : Set (SymmetricProductSpace X m)}
    (hz : IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ K₃)
    (hz₀ : IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ₀ K₃)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    (hκ1 : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ₀ e = 1)
    (hκN : ∀ e ∉ markDiscs q (2 * R), κ e = κ₀ e) {O : Set (SymmetricProductSpace X (m + 1))}
    (hO : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
      (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
    (hR : markDiscs q R ⊆ crossNbhd 1)
    (hκR : ∀ e ∈ markDiscs q R, ∀ w : ℂ, ‖w‖ ≤ t ^ 20 / t ^ 5 →
      κ (centredProj (centredLift e + w)) = 0)
    (hV : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg' : IsInvariantI g')
    {J : ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
    (hJI : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
      ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v)
    (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (neckNearDiagonal c V) g'
      (neckBasePath c χ fun _ => J)) {μ N η : ℝ} (hμ : 0 < μ)
    (hsize : ∀ q ∈ zoneCore (t ^ 5) K₃,
      g'.inner (oldPiece c ((neckAnnulus c₀ (t ^ 5)).symm q.2.1))
          (planeDeriv (oldPiece c) ((neckAnnulus c₀ (t ^ 5)).symm q.2.1)
            (planeDeriv (neckAnnulus c₀ (t ^ 5)).symm q.2.1 1))
          (planeDeriv (oldPiece c) ((neckAnnulus c₀ (t ^ 5)).symm q.2.1)
            (planeDeriv (neckAnnulus c₀ (t ^ 5)).symm q.2.1 1)) ∈ Icc μ N ∧
        g'.inner (puncturedPiece c q.2.2) (planeDeriv (puncturedPiece c) q.2.2 1)
          (planeDeriv (puncturedPiece c) q.2.2 1) ∈ Icc μ N ∧
        32 * N * ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ μ)
    (hneck : ∀ x ∈ (oldMap c).source, x ∈ (c₀.coord 0).source → t ^ 5 ≤ ‖c₀.coord 0 x‖ →
      ‖c₀.coord 0 x‖ ≤ 2 * t ^ 5 → ∀ v : ℂ, μ * ‖planeDeriv (c₀.coord 0) x v‖ ^ 2 ≤
        g'.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x v))
    (hnew : ∀ e ∉ (torusCoordinates.coord 0).symm '' closedBall 0 2, ∀ v : ℂ,
      μ * ‖v‖ ^ 2 ≤
        g'.inner (newMap c e) (planeDeriv (newMap c) e v) (planeDeriv (newMap c) e v))
    (hη : ∀ q ∈ zoneCore (t ^ 5) K₃, ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ η)
    (hη' : (B + 1) * (t ^ 20 / (t ^ 5) ^ 2) ≤ η) (hK : (m + 2) * 256 / μ * η ^ 2 ≤ K * t)
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}
    (hΘ : IsOuterProduct c c₀ (t ^ 5) χ J
        (stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β (fun _ => J) 0) →
      IsBlendStructure c c₀ (t ^ 5) (t ^ 20) β O (markDiscs q (2 * R))
        (stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β (fun _ => J) 0) →
      ∀ y ∈ Θ.source, ∀ v : Fin (m + 1 + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y (sumStructure χ J y v) =
          stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β (fun _ => J) 0 (Θ y)
            (mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y v)) :
    IsMarkedStructure c₀ K χ O q R t c β g' Θ J
      (stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β (fun _ => J) 0) := by
  obtain ⟨r1, r2, r3, r4, r5⟩ := hC.radii
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hJI' : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x : SymmetricProductSpace X (m + 1),
      (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
        ∀ v : Fin (m + 1) → ℂ, (fun _ : ℝ => J) s x v = Complex.I • v := fun _ _ => hJI
  have hpath := hz.isNearlySymmetricPathFor_stabPath hV hJ hg' hμ fun q hq =>
    ⟨(hsize q hq).1, (hsize q hq).2.1, by linarith [(hsize q hq).2.2]⟩
  have p10 : t ^ 10 ≤ t ^ 5 :=
    pow_le_pow_of_le_one hC.pos.le (hC.lt_half.le.trans (by norm_num)) (by norm_num)
  have h5 := pow_pos hC.pos 5
  exact
    { eq_I_band := fun y ⟨a, ha, hab⟩ v => hab.elim
        (fun hab => hz.stabPath_eq_I_band hV hJI' hJ h0 r1 (by linarith) (Or.inl p10)
          ⟨a, ha, hab⟩ v)
        fun hab => hz.stabPath_eq_I_band hV hJI' hJ h0 (by linarith) (by norm_num) (Or.inr r3)
          ⟨a, ha, hab⟩ v
      eq_split := fun y hy v =>
        hz.stabPath_eq_split hV hJ hχ0 (by linarith) (r3.trans_lt r4) (r5.le.trans (by norm_num)) h0
            hy
            v
      collapse := fun y a hy h2 f hfa hfb v =>
        hz.mfderiv_map_stabPath hV hJI' hJ h0 hy h2 hfa hfb v
      sum_dbar := fun p v w hp hw => by
        have harea0 := factorArea_nonneg_of_path hpath h0 hp hw
        exact (hz.stabPath_dbar_le hV hJI' hJ hg' hμ hsize hneck hnew hη hη' h0 hp hw harea0).trans
          (mul_le_mul_of_nonneg_right hK harea0)
      sum_holomorphic := hasHolomorphicSum_stabPath hV hJ hz hz₀ hκ1 hκN
        (fun x hx => let ⟨b, x₃, h, _, h', h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩) hJI
      eq_I_mark := fun y hy ⟨e, he, hey⟩ v =>
        stabPath_eq_I_of_notMem_split hV hJ hz hJI
          (mem_newMap_source_crossNbhd hC.shrunk.target (hR he)).1 (hκR e he)
          (by linarith) (r5.le.trans (by norm_num)) hey hy v
      intertwines := hΘ (isOuterProduct_stabPath hV hJ hz
          (r3.trans_lt (r4.trans_le (r5.le.trans (by norm_num)))))
        (isBlendStructure_stabPath hV hJ hz hz₀ hκ1 hκN hO hJI)
      neck_energy := fun p v w hp hband hw =>
        hz.stabPath_energy_le hV hJI' hJ hg' hμ hsize h0 hp hband hw }

/-- The split structures of a smooth family on the model are a smooth family. -/
theorem contMDiffOn_neckBasePath_family {c : BoundaryCoordinates X 1}
    (hc : (c.coord 0).target = ball 0 4)
    (hVc : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c.coord 0).source) → x ∈ V)
    (hVd : SymmetricProductSpace.mk '' {p : Fin (m + 1) → X | ¬ Function.Injective p} ⊆ V)
    (hg : IsInvariantI g) {χ : AngleTorus → ℝ} (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ)
    (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0) {s : Set ℂ}
    {F : ℂ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x}
    (hF : ∀ z ∈ s, IsNearlySymmetricPathFor SymmetricProductSpace.mk V g fun _ => F z)
    (hsm : ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (m + 1) → ℂ).tangent) 𝓘(ℝ, Fin (m + 1) → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ) (SymmetricProductSpace X (m + 1)) =>
        (⟨a.2.1, F a.1 a.2.1 a.2.2⟩ : TangentBundle 𝓘(ℝ, Fin (m + 1) → ℂ)
          (SymmetricProductSpace X (m + 1)))) (s ×ˢ univ)) :
    ContMDiffOn (𝓘(ℝ, ℂ).prod 𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent)
      𝓘(ℝ, Fin (m + 1 + 1) → ℂ).tangent ∞
      (fun a : ℂ × TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
          (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)) =>
        (⟨a.2.1, neckBasePath c χ (fun _ => F a.1) 0 a.2.1 a.2.2⟩ :
          TangentBundle 𝓘(ℝ, Fin (m + 1 + 1) → ℂ)
            (SymmetricProductSpace (ModelSurface c) (m + 1 + 1)))) (s ×ˢ univ) := by
  obtain ⟨hf, hf'⟩ := contMDiffOn_oldPiece c
  obtain ⟨hχs, hχz⟩ := contMDiff_torusFunction hc hχ hχ0
  refine contMDiffOn_splitPath_family (oldPiece c) (isOpen_torusBand c)
    (disjoint_oldPiece_torusBand c) hf hf' (isCompact_wideCore hc) (wideCore_subset c)
    (isCompact_torusCore c hc) (torusCore_subset_band c hc) hVd
    (fun x hx => mem_of_notMem_wideCore hc hVc hx) hg hF hχs (fun z => ?_) hχz hsm
  rw [torusFunction]
  split_ifs
  exacts [hχI _, ⟨le_rfl, zero_le_one⟩]

omit [CompactSpace X] in
/-- **The tuples with a point in the neck** are in the open set of the path of a long neck. -/
theorem mem_nearDiagonal_of_neck {r B l : ℝ} {c : BoundaryCoordinates X 1} {β : ℂ → ℝ}
    {χ₃ : SymmetricProductSpace X m → ℝ} {κ : AngleTorus → ℝ} {K₃ : Set (SymmetricProductSpace X m)}
    (hz : IsNeckZone c c₀ r B l β χ₃ κ K₃)
    (hV : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
    {y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1)}
    (hy : ∃ a ∈ points y, a ∈ innerSide c c₀ r ∧
      ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, newMap c e ≠ a) :
    y ∈ neckNearDiagonal c V \ neckZoneChart c c₀ r '' zoneCore r K₃ := by
  obtain ⟨a, hay, har, hne⟩ := hy
  have h4 := hz.four_mul_le
  constructor
  · by_contra hn
    obtain ⟨⟨x, e⟩, ⟨hx, q, hq, rfl⟩, rfl⟩ := not_not.1 fun hy' => hn (Or.inl hy')
    have hsrc := mem_source_of_mem_core (oldPiece c) (isOpen_torusBand c)
      (disjoint_oldPiece_torusBand c) (wideCore_subset c)
      (torusCore_subset_band c hz.shrunk.target) hx ⟨q, hq, rfl⟩
    rw [splitChart_apply, points_appendPoint, points_map, Multiset.mem_cons] at hay
    rcases hay with rfl | hay
    · exact hne q (fun h => hq (image_mono (ball_subset_ball (by norm_num)) h)) rfl
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hay
      have hbs := oldPiece_source_subset c (((mem_splitChart_source _ _ _).1 hsrc).1 b hb)
      exact hn (mem_splitNearDiagonal_of_mem _ _ _ hsrc
        (hV x ⟨b, hb, ((hz.shrunk.oldMap_mem_innerSide_iff h4 hbs).1 har).1⟩))
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨a', has, -, hval, hpts, -, hold⟩ := hz.points_zone (hz.zoneCore_subset hq)
    rw [hpts, Multiset.mem_cons, Multiset.mem_cons] at hay
    rcases hay with rfl | rfl | hay
    · exact hne _ (fun h => hq.2.2 (image_mono (ball_subset_ball (by norm_num)) h)) rfl
    · have h1 := ((hz.shrunk.oldMap_mem_innerSide_iff h4 has).1 har).2
      rw [hval] at h1
      exact hq.2.1.1.not_gt h1
    · obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.1 hay
      exact (hold b hb).2 r h4 (by linarith [hz.radius]) har

/-- At one short parameter the structures of a long neck with marked points form one operation. -/
theorem isMarkedNeck_stabPath {B ρ t : ℝ} {C : ℝ≥0} {c : BoundaryCoordinates X 1} {β : ℂ → ℝ}
    {O : Set (SymmetricProductSpace X (m + 1))}
    {Θ : OpenPartialHomeomorph (SymmetricProductSpace (X ⊕ AngleTorus) (m + 1 + 1))
      (SymmetricProductSpace (ModelSurface c) (m + 1 + 1))}
    (hC : IsNeckCoordinate c₀ B t c β) (hΘ : IsSplitMap c₀ c O (markDiscs q (2 * R)) t β Θ)
    {χ κ κ₀ : AngleTorus → ℝ} {χ₃ : SymmetricProductSpace X m → ℝ}
    {K₃ : Set (SymmetricProductSpace X m)}
    (hz : IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ K₃)
    (hz₀ : IsNeckZone c c₀ (t ^ 5) B (t ^ 20) β χ₃ κ₀ K₃)
    (hχ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ) (hχI : ∀ e, χ e ∈ Icc (0 : ℝ) 1)
    (hχ0 : ∀ e ∈ (torusCoordinates.coord 0).symm '' ball 0 (7 / 2), χ e = 0)
    (hχm : ∀ e ∈ markDiscs q (ρ / 2), χ e = 0)
    (hκ1 : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 (11 / 4), κ₀ e = 1)
    (hκm : ∀ e ∈ markDiscs q (3 / 2 * R), κ e = 0) (hκN : ∀ e ∉ markDiscs q (2 * R), κ e = κ₀ e)
    (hO : ∀ x ∈ O, ∃ (b : X) (x₃ : SymmetricProductSpace X m), points x = b ::ₘ points x₃ ∧
      (b ∈ (c₀.coord 0).source ∧ ‖c₀.coord 0 b‖ < 1) ∧ χ₃ x₃ = 1 ∧ ∀ a ∈ points x₃, a ∈ farSide c₀)
    (hfarM : ∀ x ∈ K₃, ∀ a ∈ points x, a ∉ M ∪ closure G)
    (hann : ∀ a ∈ M, ¬ (t ^ 5 ≤ ‖c₀.coord 0 a‖ ∧ ‖c₀.coord 0 a‖ ≤ 2 * t ^ 5))
    (hg : IsInvariantI g)
    (hVd : SymmetricProductSpace.mk '' {p : Fin (m + 1) → X | ¬ Function.Injective p} ⊆ V)
    (hV : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
    (hGV : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ G) → x ∈ V)
    (hG : Disjoint (closure G) (c₀.coord 0).source)
    {g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : ModelSurface c => TangentSpace 𝓘(ℝ, ℂ) p} (hg' : IsInvariantI g')
    (hold : ∀ x ∉ (c.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (oldMap c x) (planeDeriv (oldMap c) x v) (planeDeriv (oldMap c) x w) =
        g.inner x v w)
    (hnew : ∀ e ∉ (torusCoordinates.coord 0).symm '' ball 0 2, ∀ v w : ℂ,
      g'.inner (newMap c e) (planeDeriv (newMap c) e v) (planeDeriv (newMap c) e w) =
        AngleTorus.flatMetric.inner e v w) (harea : HasAreaBound g' C) {μ N η : ℝ} (hμ : 0 < μ)
    (h1 : (1 : ℝ) ∈ Icc μ N) (hsizes : ∀ ζ ∈ closedBall (0 : ℂ) 2,
      g.inner ((c₀.coord 0).symm ζ) (planeDeriv (c₀.coord 0).symm ζ 1)
        (planeDeriv (c₀.coord 0).symm ζ 1) ∈ Icc μ N)
    (hη : ∀ q ∈ zoneCore (t ^ 5) K₃, ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ η) (hNη : 32 * N * η ≤ μ)
    (hη' : (B + 1) * (t ^ 20 / (t ^ 5) ^ 2) ≤ η) (hK : (m + 2) * 256 / μ * η ^ 2 ≤ C * t)
    (hR : 0 < R) (hq : markDiscs q (2 * R) ⊆ crossNbhd 1) (hρ : ρ ≤ R) (ht15 : t ^ 15 ≤ R / 2)
    (hΘJ : ∀ (J : ∀ x : SymmetricProductSpace X (m + 1),
        TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x)
      (J' : ∀ y : SymmetricProductSpace (ModelSurface c) (m + 1 + 1),
        TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) y),
      (∀ x, (∃ a ∈ points x, a ∈ (c₀.coord 0).source) →
        ∀ v : Fin (m + 1) → ℂ, J x v = Complex.I • v) →
      IsOuterProduct c c₀ (t ^ 5) χ J J' →
      IsBlendStructure c c₀ (t ^ 5) (t ^ 20) β O (markDiscs q (2 * R)) J' →
      ∀ y ∈ Θ.source, ∀ v : Fin (m + 1 + 1) → ℂ,
        mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y (sumStructure χ J y v) =
          J' (Θ y) (mfderiv 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) 𝓘(ℝ, Fin (m + 1 + 1) → ℂ) Θ y v)) :
    IsMarkedNeck c₀ V g M G q R B C O ρ t χ c β g' Θ
      (neckNearDiagonal c V \ neckZoneChart c c₀ (t ^ 5) '' zoneCore (t ^ 5) K₃)
      fun J => stabPath c c₀ (t ^ 5) χ χ₃ κ (t ^ 20) β (fun _ => J) 0 := by
  have hc := hC.shrunk
  have hVc : ∀ x : SymmetricProductSpace X (m + 1), (∃ a ∈ points x, a ∈ (c.coord 0).source) →
      x ∈ V := fun x ⟨a, ha, hac⟩ => hV x ⟨a, ha, ((hc.mem_source a).1 hac).1⟩
  have hbase := fun (J : ℝ → ∀ x : SymmetricProductSpace X (m + 1),
      TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (m + 1) → ℂ) x) hJ =>
    isNearlySymmetricPathFor_neckBasePath (V := V) (J := J) hc.target hVc hVd hg hχ hχI hχ0 hg' hold
      hJ
  have hsize := fun q (hq : q ∈ zoneCore (t ^ 5) K₃) =>
    hz.metricSize_mem hold hnew h1 hsizes hq
  have hsmall : ∀ q ∈ zoneCore (t ^ 5) K₃, 32 * N * ‖neckTwist χ₃ κ (t ^ 20) β q‖ ≤ μ :=
    fun q hq => (mul_le_mul_of_nonneg_left (hη q hq)
        (mul_nonneg (by norm_num) (zero_le_one.trans h1.2))).trans hNη
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hκe : ∀ a ≤ R, ∀ e ∈ markDiscs q a, ∀ w : ℂ, ‖w‖ ≤ t ^ 20 / t ^ 5 →
      κ (centredProj (centredLift e + w)) = 0 := fun a ha e he w hw => by
    refine hκm _ (markDiscs_mono q (?_ : a + R / 2 ≤ 3 / 2 * R)
      (centredProj_add_mem_markDiscs he (hw.trans ?_)))
    · linarith
    · rwa [show t ^ 20 / t ^ 5 = t ^ 15 by have := hC.pos; field_simp]
  have hcross : ∀ a ≤ 2 * R, markDiscs q a ⊆ crossNbhd 1 :=
    fun a ha => (markDiscs_mono q ha).trans hq
  exact
    { toIsNeckCoordinate := hC
      toIsSplitMap := hΘ
      isInvariantI := hg'
      metric_eq := hold
      metric_new := hnew
      area_le := harea
      subset := sdiff_subset
      neck_mem := fun _ => mem_nearDiagonal_of_neck hz hV
      data := fun T hT => isNearlySymmetricData_sdiff_zone _ _ _ _ _ _ _
          hz.isCompact_zoneCore hz.zoneCore_subset (fun q hq => hz.nodup q.1 hq.1) hT
          fun q hq a ha => hz.notMem_modelMarked (fun x hx b hb hM => hfarM x hx b hb
              (Or.inl hM)) hann hq ha
      path := fun J hJ => by
        refine isNearlySymmetricPathFor_union (hz.isNearlySymmetricPathFor_stabPath hV (hbase J hJ)
          hg' hμ fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, by linarith [hsmall q hq]⟩)
          fun s hs y ⟨e, he, hey⟩ v => ?_
        have he' : e ∈ markDiscs q (ρ / 2) :=
          image_mono (iUnion_mono fun _ => ball_subset_closedBall) he
        exact stabPath_eq_I_of_cutoff hV (hbase _ (isNearlySymmetricPathFor_const hJ hs)) hz
          (notMem_punctureDisc_of_mem_crossNbhd one_le_two (hcross _ (by linarith) he'))
          (hκe _ (by linarith) e he') (hχm e he') hey v
      family := fun s F hF hsm => contMDiffOn_stabPath_family hz hV (fun z hz => hbase _ (hF z hz))
        (contMDiffOn_neckBasePath_family hc.target hVc hVd hg hχ hχI hχ0 hF hsm)
      eq_I_guard := fun J hJ y ⟨a, haG, hay⟩ v =>
        hz.stabPath_eq_I_of_point hV (hbase _ hJ) h0
          (disjoint_left.1 hG (subset_closure haG))
          (fun x hx hax => hfarM x hx a hax (Or.inr (subset_closure haG))) hay
          (fun x hx => hJ.2.1 0 h0 x (hGV x ⟨a, hx, haG⟩)) v
      isMarkedStructure := fun J hJ => by
        obtain ⟨hneck, hpunct⟩ := hz.le_metricSize hg hold hnew h1 hsizes
        have hJI := fun x hx => hJ.2.1 0 h0 x (hV x hx)
        exact isMarkedStructure_stabPath hC hz hz₀ hχ0 hκ1 hκN hO
          (hcross _ (le_mul_of_one_le_left hR.le one_le_two)) (hκe R le_rfl) hV hg' hJI (hbase _ hJ)
              hμ
          (fun q hq => ⟨(hsize q hq).1, (hsize q hq).2, hsmall q hq⟩) hneck hpunct hη hη' hK
          (hΘJ J _ hJI) }

/-- **Long necks with marked points exist.** -/
theorem exists_isMarkedNeck (hd : 0 < d) {V Ξ : Set (SymmetricProductSpace X d)}
    (ht₀ : (c₀.coord 0).target = ball 0 4) (hg : IsInvariantI g)
    (hVd : SymmetricProductSpace.mk '' {p : Fin d → X | ¬ Function.Injective p} ⊆ V)
    (hV : ∀ x : SymmetricProductSpace X d, (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ V)
    (hM : M.Finite) (hGV : ∀ x : SymmetricProductSpace X d, (∃ a ∈ points x, a ∈ G) → x ∈ V)
    (hG : Disjoint (closure G) (c₀.coord 0).source) (hΞ : Ξ.Finite)
    (hcentre : ∀ ξ ∈ Ξ, c₀.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
      ∀ a ∈ points ξ, a ∈ (c₀.coord 0).source → a = c₀.point 0)
    (hMΞ : ∀ ξ ∈ Ξ, ∀ a ∈ points ξ, a ≠ c₀.point 0 → a ∉ M)
    (hGΞ : ∀ ξ ∈ Ξ, ∀ a ∈ points ξ, a ∉ closure G) (hR : 0 < R)
    (hq : markDiscs q (2 * R) ⊆ crossNbhd 1) :
    ∃ (B : ℝ) (C : ℝ≥0) (O : Set (SymmetricProductSpace X d)), IsOpen O ∧ Ξ ⊆ O ∧
      ∀ ρ ∈ Ioo 0 R, ∃ χ : AngleTorus → ℝ, ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ χ ∧
        (∀ e, χ e ∈ Icc (0 : ℝ) 1) ∧ (∀ e ∈ crossNbhd (3 / 2), e ∉ markDiscs q ρ → χ e = 1) ∧
        ∀ᶠ t : ℝ in 𝓝[>] 0, ∃ c β g' Θ W E,
          IsMarkedNeck c₀ V g M G q R B C O ρ t χ c β g' Θ W E := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨κ, κ₀, ⟨hκ, hκI, hκ0⟩, ⟨hκ', hκI', hκ0'⟩, hκ1, hκm, hκN⟩ :=
    exists_markedPunctureCutoff q (show 3 / 2 * R < 2 * R by linarith)
  obtain ⟨B, hB, hcut⟩ := exists_neckCutoff
  obtain ⟨χ₃, K₃, O, hχ₃, hχ₃I, hχ₃0, hK₃, hnd, hfarM, hOo, hΞO, hO⟩ :=
    exists_othersCutoff ht₀ (hM.isClosed.union (isClosed_closure (s := G))) hΞ hcentre
      fun ξ hξ a ha hne h => h.elim (hMΞ ξ hξ a ha hne) (hGΞ ξ hξ a ha)
  obtain ⟨μ, N, hμ, h1, hsizes⟩ := exists_neckSize (c₀ := c₀) ht₀ hg
  obtain ⟨K, hK⟩ := exists_area_le_of_split c₀ ht₀ g hg AngleTorus.flatMetric
    AngleTorus.flatMetric_mul_I
  have hfar := fun x hx a ha => (hfarM x hx a ha).1
  obtain ⟨C, hC, hzones⟩ :=
    eventually_isNeckZone (c₀ := c₀) hB hχ₃ hχ₃I hχ₃0 hK₃ hnd hfar hκ hκI hκ0
  obtain ⟨_, _, hzones'⟩ :=
    eventually_isNeckZone (c₀ := c₀) hB hχ₃ hχ₃I hχ₃0 hK₃ hnd hfar hκ' hκI' hκ0'
  have hT : ∀ (a : ℝ) (n : ℕ) (b : ℝ), n ≠ 0 → 0 < b → ∀ᶠ t : ℝ in 𝓝[>] 0, a * t ^ n < b :=
    fun a n b hn hb => (tendsto_nhdsWithin_of_tendsto_nhds
      ((by fun_prop : Continuous fun t : ℝ => a * t ^ n).tendsto' 0 0
        (by simp [hn]))).eventually (Iio_mem_nhds hb)
  refine ⟨B, K + 1, O, hOo, hΞO, fun ρ hρ => ?_⟩
  obtain ⟨χ, hχ, hχI, hχ0, hχm, hχ1⟩ :=
    exists_markedTorusCutoff q (show ρ / 2 < ρ from half_lt_self hρ.1)
  refine ⟨χ, hχ, hχI, hχ1, ?_⟩
  filter_upwards [self_mem_nhdsWithin, hzones, hzones',
    hT (32 * N * (C + B + 1)) 10 μ (by norm_num) hμ,
    hT ((m + 2) * 256 / μ * (C + B + 1) ^ 2) 19 1 (by norm_num) one_pos,
    hT 1 15 (R / 2) (by norm_num) (div_pos hR zero_lt_two),
    eventually_exists_isSplitMap hB hOo
      (fun x hx => let ⟨b, x₃, h, h', _, h''⟩ := hO x hx; ⟨b, x₃, h, h', h''⟩)
      (isCompact_markDiscs q (2 * R)).isClosed,
    eventually_notMem_annulus (c₀ := c₀) hM,
    nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num))] with t (ht : 0 < t)
    hzone hzone' hsmall₁₀ hsmall₁₉ hsmall₁₅ hmap hann (ht2 : t < 1 / 2)
  have ht1 : t ^ 20 ≤ 1 := pow_le_one₀ ht.le (ht2.le.trans (by norm_num))
  obtain ⟨c, hc, hpt⟩ := exists_isShrunkCoordinate c₀ ht₀ (pow_pos ht 20) ht1
  obtain ⟨β, hβ⟩ := hcut (t ^ 5) (pow_pos ht 5) (pow_le_one₀ ht.le (ht2.le.trans (by norm_num)))
  obtain ⟨hz, htwist⟩ := hzone c β hc hβ
  obtain ⟨hz', -⟩ := hzone' c β hc hβ
  obtain ⟨Θ, hΘ, hΘJ⟩ := hmap c β hc hβ
  obtain ⟨g', hg', hold, hnew, harea⟩ := hK (t ^ 20) (pow_pos ht 20) ht1 c hc.target
    fun x hx => ⟨((hc.mem_source x).1 hx).1, hc.coord_eq x hx⟩
  refine ⟨c, β, g', Θ, _, _, isMarkedNeck_stabPath (η := (C + B + 1) * t ^ 10)
    ⟨ht, ht2, hc, hpt, hβ⟩ hΘ hz hz' hχ hχI hχ0 hχm hκ1 hκm hκN hO
    (fun x hx a ha => (hfarM x hx a ha).2) hann hg hVd hV hGV hG hg' hold hnew
    (HasAreaBound.mono harea (le_add_of_nonneg_right zero_le_one)) hμ h1 hsizes
    (fun q hq => (htwist q hq).trans (by gcongr; linarith)) ?_ ?_ ?_ hR hq hρ.2.le (by linarith)
    fun J J' => hΘJ χ J J'⟩
  · linarith
  · rw [show t ^ 20 / (t ^ 5) ^ 2 = t ^ 10 by field_simp]
    gcongr
    exact le_add_of_nonneg_left hC
  · push_cast
    nlinarith [mul_le_mul_of_nonneg_left hsmall₁₉.le ht.le, mul_nonneg K.coe_nonneg ht.le]

end FurtherProofs.NeckTriangles

end
