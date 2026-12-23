/-
The model of a polygon on two families of curves and its holomorphic disc at the product structure.
-/
import Canon.Lemmas.FloerAnalysis.NICE.ModelDomain
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.TupleMap
import Canon.Lemmas.FurtherProofs.TautFoliation.Polygon.Tuples

/-!
# The model of a polygon

A polygon of two families of curves with `2 * n` corners is a closed disc in the surface with its
sides alternately on curves of the two families, different sides on different curves.  For the
complex structure of the symmetric product there is a holomorphic disc from the tuple of the even
corners to the tuple of the odd ones, unique up to translation.

## Main definitions

* `FurtherProofs.TautFoliation.PolygonModel`: the data of a polygon.

## Main results

* `FurtherProofs.TautFoliation.PolygonModel.exists_whitneyDisk`: existence.
* `FurtherProofs.TautFoliation.PolygonModel.isTranslate`: uniqueness.
-/

noncomputable section

namespace FurtherProofs.TautFoliation

open Set Metric Complex Filter SymmetricProductSpace
open HeegaardFloer HeegaardFloer.ModelDisk
open FloerAnalysis.NICE
open scoped Manifold ContDiff Topology ComplexConjugate

variable {n : ℕ}

namespace PolygonAngles

variable (K : PolygonAngles n)

/-- The roots of the polynomial of the corners. -/
theorem roots_poly :
    K.poly.roots = Finset.univ.val.map fun i : Fin n => circlePoint (K.θ (2 * i)) := by
  have h : K.poly = (Finset.univ.val.map fun i : Fin n =>
      Polynomial.X - Polynomial.C (circlePoint (K.θ (2 * i)))).prod := rfl
  rw [h, ← Polynomial.roots_multiset_prod_X_sub_C (Finset.univ.val.map fun i : Fin n =>
    circlePoint (K.θ (2 * i))), Multiset.map_map]
  rfl

/-- The sides start at the even corners. -/
theorem isOnSides_poly : K.IsOnSides K.poly.roots :=
  ⟨fun i => K.θ (2 * i), fun _ => left_mem_Icc.2 (K.strictMono (Nat.lt_succ_self _)).le,
    K.roots_poly⟩

/-- The sides end at the odd corners. -/
theorem isOnSides_rotate : K.IsOnSides K.rotate.poly.roots :=
  ⟨fun i => K.θ (2 * i + 1), fun _ => right_mem_Icc.2 (K.strictMono (Nat.lt_succ_self _)).le,
    K.rotate.roots_poly⟩

/-- Numbers on sides are on the circle. -/
theorem IsOnSides.norm_eq {K : PolygonAngles n} {M : Multiset ℂ} (h : K.IsOnSides M) :
    ∀ r ∈ M, ‖r‖ = 1 := by
  obtain ⟨s, -, rfl⟩ := h
  intro r hr
  obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hr
  exact norm_circlePoint _

end PolygonAngles

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}

/-- The map `e` takes the sides of an inscribed polygon that start at even corners to the curves `i`
of a family, which are different, and each is open in the part of its curve in the closed
polygon. -/
structure HasSides (e : ℂ → S) (K : PolygonAngles n) (a : Fin d → Set S)
    (i : Fin n → Fin d) : Prop where
  injective : Function.Injective i
  side : ∀ k : Fin n, ∀ ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1)), e ζ ∈ a (i k)
  side_open : ∀ k : Fin n, ∀ ζ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1)),
    ∀ᶠ ξ in 𝓝[closedBall 0 1] ζ, e ξ ∈ a (i k) → ξ ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1))

namespace HasSides

variable {C : DiscChart S} {K : PolygonAngles n} {a : Fin d → Set S} {i : Fin n → Fin d}
  {x t : SymmetricProductSpace S d} {R : Multiset S} {M₀ M : Multiset ℂ}

/-- Numbers on the sides give points on the curves. -/
theorem exists_points (h : HasSides C.param K a i) (hM : K.IsOnSides M) :
    ∃ p : Fin n → S, (∀ k, p k ∈ a (i k)) ∧ M.map C.param = Finset.univ.val.map p := by
  obtain ⟨s, hs, rfl⟩ := hM
  exact ⟨fun k => C.param (circlePoint (s k)), fun k => h.side k _ ⟨s k, hs k, rfl⟩,
    by rw [Multiset.map_map]; rfl⟩

/-- A tuple with one point on each side is in the torus. -/
theorem mem_torus (h : HasSides C.param K a i) (hd : Pairwise (Function.onFun Disjoint a))
    (hx : x ∈ torus a) (hM₀ : K.IsOnSides M₀) (hpx : points x = M₀.map C.param + R)
    (hM : K.IsOnSides M) (ht : points t = M.map C.param + R) : t ∈ torus a := by
  obtain ⟨p, hp, hpe⟩ := h.exists_points hM₀
  exact (mem_torus_iff_add hd hx h.injective hp (hpe ▸ hpx) ht).2 (h.exists_points hM)

/-- The points in the chart of a tuple in the torus are one on each of the curves. -/
theorem exists_of_mem_torus (h : HasSides C.param K a i) (hd : Pairwise (Function.onFun Disjoint a))
    (hx : x ∈ torus a) (hM₀ : K.IsOnSides M₀) (hpx : points x = M₀.map C.param + R)
    (hM : ∀ r ∈ M, r ∈ closedBall (0 : ℂ) 1) (ht : points t = M.map C.param + R)
    (htT : t ∈ torus a) :
    ∃ ζ : Fin n → ℂ, (∀ k, ζ k ∈ closedBall (0 : ℂ) 1 ∧ C.param (ζ k) ∈ a (i k)) ∧
      M = Finset.univ.val.map ζ := by
  obtain ⟨p, hp, hpe⟩ := h.exists_points hM₀
  obtain ⟨q, hq, hqe⟩ := (mem_torus_iff_add hd hx h.injective hp (hpe ▸ hpx) ht).1 htT
  have hback : (M.map C.param).map C.coord = M := by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id M]
    exact Multiset.map_congr rfl fun r hr => C.coord_param r (hM r hr)
  refine ⟨fun k => C.coord (q k), fun k => ?_, by rw [← hback, hqe, Multiset.map_map]; rfl⟩
  obtain ⟨r, hr, hre⟩ := Multiset.mem_map.1
    (hqe ▸ Multiset.mem_map_of_mem q (Finset.mem_univ_val k) : q k ∈ M.map C.param)
  beta_reduce
  rw [← hre, C.coord_param r (hM r hr)]
  exact ⟨hM r hr, hre ▸ hq k⟩

end HasSides

/-! ### The sides over a half of the circle -/

/-- The lower coefficients of the monic polynomial with given roots. -/
def rootCoefficients (ζ : Fin n → ℂ) : Fin n → ℂ := coefficients (fun z => z) (mk ζ)

/-- The coefficients depend continuously on the roots. -/
theorem continuous_rootCoefficients : Continuous (rootCoefficients : (Fin n → ℂ) → Fin n → ℂ) :=
  continuous_coefficients_id.comp mk.continuous

/-- The roots belong to the coefficients. -/
theorem roots_eq_iff {c ζ : Fin n → ℂ} :
    (monicPolynomial c).roots = Finset.univ.val.map ζ ↔ c = rootCoefficients ζ := by
  have h : (monicPolynomial (rootCoefficients ζ)).roots = Finset.univ.val.map ζ := by
    rw [rootCoefficients, roots_monicPolynomial_coefficients, Multiset.map_id', points_mk,
      ← Fin.univ_val_map]
  refine ⟨fun hc => monicPolynomial_injective ?_, fun hc => hc ▸ h⟩
  rw [← prod_roots_monicPolynomial, hc, ← h, prod_roots_monicPolynomial]

/-- The coefficients of the tuples with one number on each side are a closed set. -/
theorem isClosed_isOnSides (K : PolygonAngles n) :
    IsClosed {c : Fin n → ℂ | K.IsOnSides (monicPolynomial c).roots} := by
  have h : {c : Fin n → ℂ | K.IsOnSides (monicPolynomial c).roots} =
      rootCoefficients '' univ.pi fun k : Fin n => arc (K.θ (2 * k)) (K.θ (2 * k + 1)) := by
    ext c
    constructor
    · rintro ⟨s, hs, hc⟩
      exact ⟨_, fun k _ => ⟨s k, hs k, rfl⟩, (roots_eq_iff.1 hc).symm⟩
    · rintro ⟨ζ, hζ, rfl⟩
      choose s hs hsζ using fun k => hζ k trivial
      exact ⟨s, hs, roots_eq_iff.2 (congrArg _ (funext fun k => (hsζ k).symm))⟩
  rw [h]
  exact ((isCompact_univ_pi fun k => isCompact_arc _ _).image continuous_rootCoefficients).isClosed

namespace HasSides

variable {C : DiscChart S} {K : PolygonAngles n} {a : Fin d → Set S} {i : Fin n → Fin d}

/-- **Over a half of the circle** a continuous family of tuples with one point on each of the curves
has one on each side, when it has so at `-i`. -/
theorem isOnSides_of_halfCircle (h : HasSides C.param K a i) (hac : ∀ k, IsClosed (a k))
    (hd : Pairwise (Function.onFun Disjoint a)) {e : ℂ → Fin n → ℂ}
    (he : ContinuousOn e (closedBall 0 1)) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (h0 : K.IsOnSides (monicPolynomial (e (-I))).roots)
    (hmem : ∀ z : ℂ, ‖z‖ = 1 → 0 ≤ σ * z.re → ∃ ζ : Fin n → ℂ,
      (∀ k, ζ k ∈ closedBall (0 : ℂ) 1 ∧ C.param (ζ k) ∈ a (i k)) ∧
        (monicPolynomial (e z)).roots = Finset.univ.val.map ζ)
    {z : ℂ} (hz : ‖z‖ = 1) (hre : 0 ≤ σ * z.re) : K.IsOnSides (monicPolynomial (e z)).roots := by
  set P : Fin n → Set ℂ := fun k => closedBall 0 1 ∩ C.param ⁻¹' a (i k)
  have hP : IsCompact (univ.pi P) := isCompact_univ_pi fun k =>
    (isCompact_closedBall 0 1).inter_right ((hac _).preimage C.continuous_param)
  set E : Fin n → Set (Fin n → ℂ) := fun k => rootCoefficients ''
    (univ.pi P ∩ (fun ζ => ζ k) ⁻¹' (P k \ arc (K.θ (2 * k)) (K.θ (2 * k + 1))))
  have hE : IsClosed (⋃ k, E k) := isClosed_iUnion_of_finite fun k =>
    ((hP.inter_right ((isClosed_sep_diff C.continuous_param.continuousOn (hac _)
      (h.side_open k)).preimage (continuous_apply k))).image continuous_rootCoefficients).isClosed
  refine mem_of_halfCircle (isClosed_isOnSides K) hE (Set.disjoint_left.2 ?_) he hσ h0
    (fun w hw hwre => ?_) hz hre
  · rintro c ⟨s, hs, hc⟩ hcE
    obtain ⟨k, ζ, ⟨hζ, hζk, hζk'⟩, rfl⟩ := mem_iUnion.1 hcE
    obtain ⟨l, -, hl⟩ := Multiset.mem_map.1 (hc ▸ roots_eq_iff.2 rfl ▸
      Multiset.mem_map_of_mem ζ (Finset.mem_univ_val k) :
        ζ k ∈ Finset.univ.val.map fun l => circlePoint (s l))
    have hli : C.param (ζ k) ∈ a (i l) := hl ▸ h.side l _ ⟨s l, hs l, rfl⟩
    obtain rfl : l = k := h.injective (by_contra fun hne =>
      Set.disjoint_left.1 (hd hne) hli hζk.2)
    exact hζk' ⟨s l, hs l, hl⟩
  · obtain ⟨ζ, hζ, hr⟩ := hmem w hw hwre
    by_cases hall : ∀ k : Fin n, ζ k ∈ arc (K.θ (2 * k)) (K.θ (2 * k + 1))
    · choose s hs hsζ using hall
      exact Or.inl ⟨s, hs, by
        rw [hr]; exact congrArg (Multiset.map · _) (funext fun k => (hsζ k).symm)⟩
    · push Not at hall
      obtain ⟨k, hk⟩ := hall
      exact Or.inr (mem_iUnion.2 ⟨k, ζ, ⟨fun l _ => hζ l, hζ k, hk⟩, (roots_eq_iff.1 hr).symm⟩)

end HasSides

/-! ### The model -/

/-- A polygon of two families of curves at two tuples: a disc chart, with the sides of an inscribed
polygon alternately on curves of the two families, different sides on different curves, and the
tuples made of the even and the odd corners and of common points outside. -/
structure PolygonModel (n : ℕ) (a b : Fin d → Set S) (x y : SymmetricProductSpace S d) where
  /-- The chart of the polygon. -/
  chart : DiscChart S
  /-- The angles of the corners. -/
  angles : PolygonAngles n
  mem_torus : x ∈ torus a
  mem_torus' : x ∈ torus b
  /-- The points of the tuples outside the polygon. -/
  rest : Multiset S
  rest_notMem : ∀ q ∈ rest, q ∉ chart.param '' closedBall 0 1
  points_eq : points x = angles.poly.roots.map chart.param + rest
  points_eq' : points y = angles.rotate.poly.roots.map chart.param + rest
  /-- The curves of the sides that start at even corners. -/
  i : Fin n → Fin d
  /-- The curves of the sides that start at odd corners. -/
  j : Fin n → Fin d
  sides : HasSides chart.param angles a i
  sides' : HasSides chart.param angles.rotate b j

/-- A disc of a bigon takes the open disc into itself. -/
theorem norm_lt_of_isDiscMap {φ₀ φ₁ : ℝ} {p : ℂ → ℂ} (hp : IsDiscMap φ₀ φ₁ p) (h01 : φ₀ < φ₁)
    (h10 : φ₁ < φ₀ + 2 * Real.pi) {z : ℂ} (hz : ‖z‖ < 1) : ‖p z‖ < 1 := by
  obtain ⟨a, c, ha, hc, he⟩ := hp.exists_eq_blaschke h01 h10
  rw [he z (mem_closedBall_zero_iff.2 hz.le), norm_mul, hc, one_mul]
  exact norm_blaschke_lt_one ha hz

/-- The coefficients of a member of the pencil. -/
theorem PolygonAngles.monicPolynomial_pencil (K : PolygonAngles n) (w : ℂ) :
    monicPolynomial (fun i : Fin n => (K.pencil w).coeff i) = K.pencil w :=
  monicPolynomial_coeff (K.monic_pencil w) (K.natDegree_pencil w)

/-- The roots of a member of the pencil. -/
theorem PolygonAngles.mem_roots_pencil (K : PolygonAngles n) {w r : ℂ} :
    r ∈ (K.pencil w).roots ↔ (K.pencil w).eval r = 0 :=
  Polynomial.mem_roots (K.monic_pencil w).ne_zero

namespace PolygonModel

variable {a b : Fin d → Set S} {x y : SymmetricProductSpace S d} (M : PolygonModel n a b x y)

/-- The even corners are the ends of the sides that start at odd corners. -/
theorem isOnSides_rotate : M.angles.rotate.IsOnSides M.angles.poly.roots :=
  M.angles.poly_rotate_rotate ▸ M.angles.rotate.isOnSides_rotate

/-- The number of the points. -/
theorem add_card_rest : n + Multiset.card M.rest = d := by
  have h := congrArg Multiset.card M.points_eq
  rw [card_points, Multiset.card_add, Multiset.card_map, M.angles.roots_poly,
    Multiset.card_map] at h
  simpa using h.symm

variable [RiemannSurface S] [Nonempty S]

/-- **Existence of the disc of a polygon.** -/
theorem exists_whitneyDisk (hda : Pairwise (Function.onFun Disjoint a))
    (hdb : Pairwise (Function.onFun Disjoint b)) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk (torus a) (torus b) x y u ∧
      IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u ∧
      ∃ p, IsDiscMap M.angles.total M.angles.rotate.total p ∧ ∀ z : closedBall (0 : ℂ) 1,
        points (u z) = (M.angles.pencil (p z)).roots.map M.chart.param + M.rest := by
  obtain ⟨p, hp⟩ := exists_isDiscMap M.angles.total_lt M.angles.total_lt'
  have he := M.angles.isTupleMap_of_isDiscMap hp
  obtain ⟨u, hu, hpts⟩ := exists_disk_of_coefficients M.chart M.rest M.add_card_rest
    he.continuousOn he.differentiableOn fun z hz r hr => by
      rw [M.angles.monicPolynomial_pencil, M.angles.mem_roots_pencil] at hr
      exact mem_ball_zero_iff.2 (M.angles.norm_lt_of_eval (norm_lt_of_isDiscMap hp
        M.angles.total_lt M.angles.total_lt' (mem_ball_zero_iff.1 hz)) hr)
  refine ⟨u, isWhitneyDisk_of_forall u (fun h => ext ?_) (fun h => ext ?_)
    (fun z hz hre => ?_) (fun z hz hre => ?_), hu, p, hp, fun z => ?_⟩
  · rw [hpts, he.apply_neg_I, M.points_eq]
  · rw [hpts, he.apply_I, M.points_eq']
  · exact M.sides.mem_torus hda M.mem_torus M.angles.isOnSides_poly M.points_eq
      (he.right z hz hre) (hpts z)
  · exact M.sides'.mem_torus hdb M.mem_torus' M.isOnSides_rotate M.points_eq
      (he.left z hz hre) (hpts z)
  · rw [hpts, M.angles.monicPolynomial_pencil]

/-- Every disc of the polygon that avoids a dense part of the outside is given by a disc of the
inscribed polygon. -/
theorem exists_isTupleMap (hac : ∀ k, IsClosed (a k)) (hbc : ∀ k, IsClosed (b k))
    (hda : Pairwise (Function.onFun Disjoint a)) (hdb : Pairwise (Function.onFun Disjoint b))
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (hW : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hU : ∀ q ∉ M.chart.param '' ball 0 1, q ∈ closure (avoidedPoints u)) :
    ∃ e, M.angles.IsTupleMap e ∧ ∀ z : closedBall (0 : ℂ) 1,
      points (u z) = (monicPolynomial (e z)).roots.map M.chart.param + M.rest := by
  set K := M.angles
  set C := M.chart
  have hcb : ∀ {K' : PolygonAngles n} {N : Multiset ℂ}, K'.IsOnSides N →
      ∀ r ∈ N, r ∈ closedBall (0 : ℂ) 1 := fun h r hr =>
    mem_closedBall_zero_iff.2 (h.norm_eq r hr).le
  have hext : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => by
    rw [diskExtension, dif_pos z.2]
  have hI : (-I) ∈ closedBall (0 : ℂ) 1 := by simp
  have hI' : I ∈ closedBall (0 : ℂ) 1 := by simp
  have hm : points (diskExtension u (-I)) = K.poly.roots.map C.param + M.rest := by
    rw [hext ⟨-I, hI⟩, hW.1 ⟨-I, hI⟩ rfl, M.points_eq]
  have hp : points (diskExtension u I) = K.rotate.poly.roots.map C.param + M.rest := by
    rw [hext ⟨I, hI'⟩, hW.2.1 ⟨I, hI'⟩ rfl, M.points_eq']
  obtain ⟨hM, hc, hd⟩ := exists_points_eq C M.rest_notMem (hcb K.isOnSides_poly)
    (hcb K.rotate.isOnSides_poly) (Multiset.disjoint_left.2 fun {r} h h' =>
      K.eval_poly_ne_zero ((Polynomial.mem_roots K.monic_poly.ne_zero).1 h)
        ((Polynomial.mem_roots K.rotate.monic_poly.ne_zero).1 h')) hu hm hp hU
  choose! N hN hNb hNp using hM
  have hsum : ∀ j : ℕ, ∀ z ∈ closedBall (0 : ℂ) 1,
      ((N z).map (· ^ j)).sum = ((points (diskExtension u z)).map (C.coordPow j)).sum :=
    fun j z hz => by rw [hNp z hz, C.sum_coordPow j (hNb z hz) M.rest_notMem]
  obtain ⟨e, hec, hed, he⟩ := exists_coefficients (n := n) (A := closedBall 0 1) (B := ball 0 1)
    (M := N) (fun z hz => by rw [hN z hz, K.roots_poly]; simp)
    (fun j => (hc j).congr (hsum j))
    fun j => (hd j).congr fun z hz => hsum j z (ball_subset_closedBall hz)
  have hpts : ∀ z : closedBall (0 : ℂ) 1,
      points (u z) = (monicPolynomial (e z)).roots.map C.param + M.rest := fun z => by
    rw [he z z.2, ← hNp z z.2, hext]
  -- the roots at the ends
  have hback : ∀ {N' : Multiset ℂ}, (∀ r ∈ N', r ∈ closedBall (0 : ℂ) 1) →
      (N'.map C.param).map C.coord = N' := fun {N'} h => by
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id N']
    exact Multiset.map_congr rfl fun r hr => C.coord_param r (h r hr)
  have hend : ∀ {K' : PolygonAngles n} {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      points (diskExtension u z) = K'.poly.roots.map C.param + M.rest →
      monicPolynomial (e z) = K'.poly := fun {K' z} hz h => by
    have h1 := hback (hNb z hz)
    rw [add_right_cancel ((hNp z hz).symm.trans h), hback (hcb K'.isOnSides_poly), ← he z hz] at h1
    have h2 := monicPolynomial_coeff K'.monic_poly K'.natDegree_poly
    rw [← h2, ← prod_roots_monicPolynomial (e z), ← h1, ← prod_roots_monicPolynomial, h2]
  have h0 : monicPolynomial (e (-I)) = K.poly := hend hI hm
  refine ⟨e, ⟨hec, hed, fun z hz hre => ?_, fun z hz hre => ?_, h0, hend hI' hp⟩, hpts⟩
  · refine M.sides.isOnSides_of_halfCircle hac hda hec (σ := 1) (Or.inl rfl)
      (h0 ▸ K.isOnSides_poly) (fun w hw hwr => ?_) hz (by simpa using hre)
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    exact M.sides.exists_of_mem_torus hda M.mem_torus K.isOnSides_poly M.points_eq
      (he w hwc ▸ hNb w hwc) (hpts ⟨w, hwc⟩) (hW.2.2.1 ⟨w, hwc⟩ hw (by simpa using hwr))
  · refine M.sides'.isOnSides_of_halfCircle hbc hdb hec (σ := -1) (Or.inr rfl)
      (h0 ▸ M.isOnSides_rotate) (fun w hw hwr => ?_) hz (by simpa using hre)
    have hwc : w ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hw.le
    exact M.sides'.exists_of_mem_torus hdb M.mem_torus' M.isOnSides_rotate M.points_eq
      (he w hwc ▸ hNb w hwc) (hpts ⟨w, hwc⟩) (hW.2.2.2 ⟨w, hwc⟩ hw (by simpa using hwr))

/-- **Uniqueness of the disc of a polygon.** -/
theorem isTranslate (hac : ∀ k, IsClosed (a k)) (hbc : ∀ k, IsClosed (b k))
    (hda : Pairwise (Function.onFun Disjoint a)) (hdb : Pairwise (Function.onFun Disjoint b))
    {u v : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
    (huW : IsWhitneyDisk (torus a) (torus b) x y u) (hvW : IsWhitneyDisk (torus a) (torus b) x y v)
    (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI u)
    (hv : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) StandardDisk.smulI v)
    (huU : ∀ q ∉ M.chart.param '' ball 0 1, q ∈ closure (avoidedPoints u))
    (hvU : ∀ q ∉ M.chart.param '' ball 0 1, q ∈ closure (avoidedPoints v)) :
    IsTranslate u v := by
  obtain ⟨e, he, hpu⟩ := M.exists_isTupleMap hac hbc hda hdb huW hu huU
  obtain ⟨e', he', hpv⟩ := M.exists_isTupleMap hac hbc hda hdb hvW hv hvU
  obtain ⟨c, hc, hee⟩ := he.exists_translate he'
  refine isTranslate_of_points_eq hc fun z => ?_
  rw [hpv, hpu, coe_diskTranslation, hee z z.2]

end PolygonModel

end FurtherProofs.TautFoliation
