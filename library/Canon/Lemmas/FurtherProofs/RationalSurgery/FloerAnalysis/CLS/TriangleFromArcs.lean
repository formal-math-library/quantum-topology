/-
Classes of triangles with given arcs on their edges.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.CLS.GeneratorsJoined
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.ClassEdges

/-!
# Classes of triangles from arcs

On a closed surface let arcs on three families of curves join three corners, and let no map to the
circle turn in total along them.  For two or more entries, or one and a genus at most one, they
bound a Whitney triangle: the second and third arcs make one path in the union of their tori,
homotopic to the first.  Its class
has a domain that jumps across each curve by the passages of the given arcs.

## Main results

* `FloerAnalysis.Surgery.displacement_curvePath`: the turns of a map along an arc of a lift.
* `FloerAnalysis.Surgery.exists_isWhitneyDisk_of_turns`: the disc between two paths.
* `FloerAnalysis.Surgery.exists_triangleClass_of_arcs`: the class, its domain and its edges.
-/

noncomputable section

open Set Function Metric HeegaardFloer HeegaardFloer.CurveFamily Manifold3
open scoped Real unitInterval

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis

/-- The turns of a map to the circle along an arc of a curve, read on a lift. -/
theorem displacement_curvePath {S : Type*} [TopologicalSpace S] {g : C(S, Circle)}
    {c : Circle → S} (hc : Continuous c) {H : ℝ → ℝ} (hH : IsCircleLift g c H) (s t : ℝ) :
    Circle.displacement g (curvePath c hc s t) = (H t - H s) / (2 * π) := by
  have := hH.1
  rw [Circle.displacement_eq g _ ⟨fun r : I => H ((1 - (r : ℝ)) * s + r * t), by fun_prop⟩
    fun r => hH.2 _]
  simp

/-- A point of the left half circle is on the left side of the strip, in the first half of it
below the middle and in the second half above. -/
theorem exists_strip_zero_eq {z : ℂ} (hz : ‖z‖ = 1) (hr : z.re ≤ 0) :
    ∃ t : I, (WhitneyPath.strip (t, 0) : ℂ) = z ∧ (z.im ≤ 0 → (t : ℝ) ≤ 1 / 2) ∧
      (0 ≤ z.im → 1 / 2 ≤ (t : ℝ)) := by
  have h1 := Real.neg_pi_div_two_le_arcsin z.im
  have h2 := Real.arcsin_le_pi_div_two z.im
  have hπ := Real.pi_pos
  have hl : 0 ≤ 1 / 2 + Real.arcsin z.im / π := by
    have : -(1 / 2 : ℝ) ≤ Real.arcsin z.im / π := by rw [le_div_iff₀ hπ]; linarith
    linarith
  have hu : 1 / 2 + Real.arcsin z.im / π ≤ 1 := by
    have : Real.arcsin z.im / π ≤ 1 / 2 := by rw [div_le_iff₀ hπ]; linarith
    linarith
  refine ⟨⟨1 / 2 + Real.arcsin z.im / π, hl, hu⟩, ?_, fun h => ?_, fun h => ?_⟩
  · rw [coe_strip_left]
    conv_rhs => rw [Polygon.eq_exp_pi_sub_arcsin hz hr]
    congr 3
    dsimp only
    field_simp
    ring
  · have : Real.arcsin z.im / π ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (Real.arcsin_nonpos.2 h) hπ.le
    dsimp only
    linarith
  · have : 0 ≤ Real.arcsin z.im / π := div_nonneg (Real.arcsin_nonneg.2 h) hπ.le
    dsimp only
    linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {g d : ℕ} {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}

/-- **A disc between two paths** along which every map to the circle turns equally often, for
two or more entries, or one and a genus at most one. -/
theorem exists_isWhitneyDisk_of_turns (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) {Tα Tβ : Set (SymmetricProductSpace S d)} (pa pb : Path x y)
    (ha : ∀ t, pa t ∈ Tα) (hb : ∀ t, pb t ∈ Tβ)
    (h : ∀ u : C(S, Circle), Circle.displacement (ClassExistence.productMap (d := d) u) pa =
      Circle.displacement (ClassExistence.productMap (d := d) u) pb) :
    ∃ u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d),
      IsWhitneyDisk Tα Tβ x y u ∧
        ∀ t, u (WhitneyPath.strip (t, 1)) = pa t ∧ u (WhitneyPath.strip (t, 0)) = pb t := by
  have := hS.pathConnectedSpace
  rcases hd with hd | ⟨rfl, hg⟩
  · exact ClassExistence.exists_isWhitneyDisk hS hd pa pb ha hb fun u =>
      Joined.homotopic_map_of_displacement_eq _ _ _ (h u)
  -- with one entry the symmetric product is the surface
  have hbij : Bijective fun s : S => SymmetricProductSpace.mk fun _ : Fin 1 => s := by
    refine ⟨fun s s' e => ?_, fun z => ?_⟩
    · obtain ⟨π₁, hπ₁⟩ := (SymmetricProductSpace.mk_eq_mk_iff _ _).1 e
      exact (congrFun hπ₁ 0).symm
    · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective z
      exact ⟨p 0, congrArg _ (funext fun i => congrArg p (Subsingleton.elim _ _))⟩
  have hc : Continuous fun s : S => SymmetricProductSpace.mk fun _ : Fin 1 => s :=
    SymmetricProductSpace.mk.continuous.comp (continuous_pi fun _ => continuous_id)
  have : CompactSpace S := hS.compactSpace
  let e : S ≃ₜ SymmetricProductSpace S 1 :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij) hc
  let ψ : C(SymmetricProductSpace S 1, S) := ⟨e.symm, e.symm.continuous⟩
  have hu : ∀ (u : C(S, Circle)) {x' y' : SymmetricProductSpace S 1} (p : Path x' y'),
      Circle.displacement u (p.map ψ.continuous) =
        Circle.displacement (ClassExistence.productMap (d := 1) u) p := by
    intro u x' y' p
    obtain ⟨L, hL⟩ := Circle.exists_angle (ClassExistence.productMap (d := 1) u) p
    rw [Circle.displacement_eq _ p L hL, Circle.displacement_eq u _ L fun r => ?_]
    rw [hL r, ← e.apply_symm_apply (p r)]
    show ClassExistence.productMap u (SymmetricProductSpace.mk fun _ => e.symm (p r)) = _
    simp [ClassExistence.productMap_mk, ψ]
  have hγ := Joined.homotopic_refl_of_displacement hS
    (fun o => SmallGenus.mul_comm_fundamentalGroup hS hg o)
    ((pb.map ψ.continuous).trans (pa.map ψ.continuous).symm) fun u => by
      rw [Circle.displacement_trans, Circle.displacement_symm, hu, hu, h u, add_neg_cancel]
  have hba : Path.Homotopic.Quotient.mk (pb.map ψ.continuous) =
      Path.Homotopic.Quotient.mk (pa.map ψ.continuous) := by
    have h1 := congrArg (fun r => Path.Homotopic.Quotient.trans r
      (Path.Homotopic.Quotient.mk (pa.map ψ.continuous))) (Path.Homotopic.Quotient.eq.2 hγ)
    simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.map_symm,
      Path.Homotopic.Quotient.mk_symm] using h1
  have hid : ∀ {x' y' : SymmetricProductSpace S 1} (p : Path x' y'),
      ((p.map ψ.continuous).map e.continuous).cast (e.apply_symm_apply x').symm
        (e.apply_symm_apply y').symm = p := fun p =>
    Path.ext (funext fun r => e.apply_symm_apply (p r))
  obtain ⟨H⟩ := (Path.Homotopic.Quotient.exact hba).map ⟨e, e.continuous⟩
  obtain ⟨H'⟩ : pb.Homotopic pa :=
    ⟨((H.pathCast (e.apply_symm_apply x).symm (e.apply_symm_apply y).symm).cast (hid pb)
      (hid pa))⟩
  obtain ⟨u, hu', hbd, -⟩ := exists_isWhitneyDisk_of_homotopic ha hb H'
  exact ⟨u, hu', hbd⟩

/-- **A class of triangles from arcs.**  Angles of the three corners on the three families along
whose arcs no map to the circle turns in total are the edges of the domain of a class. -/
theorem exists_triangleClass_of_arcs (hS : Surface.IsOfType S g 0 0)
    (hd : 2 ≤ d ∨ (d = 1 ∧ g ≤ 1)) (ha : IsCurveFamily a) (hb : IsCurveFamily b)
      (hc : IsCurveFamily c)
    {sa ea sb eb sc ec : Fin d → ℝ}
    (hsa : SymmetricProductSpace.mk (fun k => a k (Circle.exp (sa k))) = x)
    (hea : SymmetricProductSpace.mk (fun k => a k (Circle.exp (ea k))) = v)
    (hsc : SymmetricProductSpace.mk (fun k => c k (Circle.exp (sc k))) = v)
    (hec : SymmetricProductSpace.mk (fun k => c k (Circle.exp (ec k))) = y)
    (hsb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (sb k))) = y)
    (heb : SymmetricProductSpace.mk (fun k => b k (Circle.exp (eb k))) = x)
    (hsum : ∀ (g : C(S, Circle)) (Ha Hb Hc : Fin d → ℝ → ℝ),
      (∀ k, IsCircleLift g (a k) (Ha k)) → (∀ k, IsCircleLift g (b k) (Hb k)) →
      (∀ k, IsCircleLift g (c k) (Hc k)) →
      ∑ k, (Ha k (ea k) - Ha k (sa k)) + ∑ k, (Hb k (eb k) - Hb k (sb k)) +
        ∑ k, (Hc k (ec k) - Hc k (sc k)) = 0) :
    ∃ (ψ : TriangleClass (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c)) x y v)
      (f : S → ℤ),
      (∀ w ∈ (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ,
        ∀ w' ∈ connectedComponentIn (circleSet a ∪ circleSet b ∪ circleSet c)ᶜ w, f w' = f w) ∧
      (∀ p, p ∉ circleSet a → p ∉ circleSet b → p ∉ circleSet c →
        ∀ n, IsTriangleMultiplicity p ψ n ↔ n = f p) ∧
      HasEdgeEnds f a (circleSet b ∪ circleSet c) x v sa ea ∧
      HasEdgeEnds f c (circleSet a ∪ circleSet b) v y sc ec ∧
      HasEdgeEnds f b (circleSet a ∪ circleSet c) y x sb eb := by
  set A := fun k => curvePath (a k) (ha.continuous k) (sa k) (ea k)
  set B := fun k => (curvePath (b k) (hb.continuous k) (sb k) (eb k)).symm
  set C := fun k => (curvePath (c k) (hc.continuous k) (sc k) (ec k)).symm
  set pa := ((Path.pi A).map SymmetricProductSpace.mk.continuous).cast hsa.symm hea.symm
  set pB := ((Path.pi B).map SymmetricProductSpace.mk.continuous).cast heb.symm hsb.symm
  set pC := ((Path.pi C).map SymmetricProductSpace.mk.continuous).cast hec.symm hsc.symm
  have hB : ∀ r, pB r ∈ torus (range ∘ b) := fun r => ⟨fun k => B k r, fun k => ⟨_, rfl⟩, rfl⟩
  have hC : ∀ r, pC r ∈ torus (range ∘ c) := fun r => ⟨fun k => C k r, fun k => ⟨_, rfl⟩, rfl⟩
  obtain ⟨u, hu, hbd⟩ := exists_isWhitneyDisk_of_turns hS hd pa (pB.trans pC)
    (Tα := torus (range ∘ a)) (Tβ := torus (range ∘ b) ∪ torus (range ∘ c))
    (fun r => ⟨fun k => A k r, fun k => ⟨_, rfl⟩, rfl⟩)
    (fun r => by
      rw [Path.trans_apply]
      split
      exacts [Or.inl (hB _), Or.inr (hC _)])
    fun w => by
      have := hS.pathConnectedSpace
      rw [Circle.displacement_trans, Joined.displacement_productMap,
        Joined.displacement_productMap, Joined.displacement_productMap]
      choose Ha hHa using fun k => exists_isCircleLift w (ha.continuous k)
      choose Hb hHb using fun k => exists_isCircleLift w (hb.continuous k)
      choose Hc hHc using fun k => exists_isCircleLift w (hc.continuous k)
      simp only [A, B, C, Circle.displacement_symm, displacement_curvePath _ (hHa _),
        displacement_curvePath _ (hHb _), displacement_curvePath _ (hHc _),
        ← Finset.sum_div, Finset.sum_neg_distrib]
      have h := hsum w Ha Hb Hc hHa hHb hHc
      field_simp
      linarith
  have hleft : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (z : ℂ).re ≤ 0 →
      ((z : ℂ).im ≤ 0 → u z ∈ torus (range ∘ b)) ∧
        (0 ≤ (z : ℂ).im → u z ∈ torus (range ∘ c)) := fun z hz hr => by
    obtain ⟨t, ht, hlo, hhi⟩ := exists_strip_zero_eq hz hr
    obtain rfl : WhitneyPath.strip (t, 0) = z := Subtype.ext ht
    rw [(hbd t).2, Path.trans_apply]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [dif_pos (hlo h)]
      exact hB _
    · rcases (hhi h).eq_or_lt with e | e
      · rw [dif_pos e.ge, show (⟨2 * (t : ℝ), _⟩ : I) = 1 from Subtype.ext (by
          simp only [Icc.coe_one]; linarith), pB.target, ← pC.source]
        exact hC _
      · rw [dif_neg (not_le.2 e)]
        exact hC _
  obtain ⟨hu₁, hu₂, hu₃, -⟩ := id hu
  have hW : IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
      x y v u := by
    refine ⟨hu₁, fun z hz => ?_, hu₂, hu₃, fun z hz hr hi => (hleft z hz hr).1 hi,
      fun z hz hr hi => (hleft z hz hr).2 hi⟩
    have hh : ((⟨1 / 2, by norm_num, by norm_num⟩ : I) : ℝ) = 1 / 2 := rfl
    obtain rfl : WhitneyPath.strip (⟨1 / 2, by norm_num, by norm_num⟩, 0) = z := by
      refine Subtype.ext (Eq.trans ?_ hz.symm)
      rw [coe_strip_left, hh]
      norm_num [Complex.exp_pi_mul_I]
    rw [(hbd _).2, Path.trans_apply, dif_pos hh.le]
    exact (congrArg pB (Subtype.ext (by simp))).trans pB.target
  -- the boundary lifts
  set V : ℕ → Fin d → ℝ → ℝ := fun i k τ => match i with
    | 0 => sa k + (τ / π + 1 / 2) * (ea k - sa k)
    | 1 => sc k + 2 * (τ / π - 1 / 2) * (ec k - sc k)
    | _ => sb k + 2 * (τ / π - 1) * (eb k - sb k) with hV
  have hπ := Real.pi_pos
  have hext : ∀ {τ : ℝ} {z : closedBall (0 : ℂ) 1}, Complex.exp (τ * Complex.I) = z →
      diskExtension u (Complex.exp (τ * Complex.I)) = u z := fun {τ z} h => by
    rw [h, diskExtension, dif_pos (Subtype.coe_prop _), Subtype.coe_eta]
  have hl0 : IsBoundaryLift a u (-(π / 2)) (π / 2) (V 0) := by
    refine ⟨fun k => by simp only [hV]; fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π + 1 / 2 ∈ Icc (0 : ℝ) 1 := by
      rw [mem_Icc, div_add_div _ _ hπ.ne' two_ne_zero, le_div_iff₀ (by positivity),
        div_le_one (by positivity)]
      constructor <;> nlinarith [hτ.1, hτ.2]
    rw [hext (z := WhitneyPath.strip (⟨_, h1⟩, 1)) (by
      rw [coe_strip_right]; congr 3; field_simp; ring), (hbd _).1]
    refine congrArg _ (funext fun k => congrArg (a k) (congrArg Circle.exp ?_))
    simp only [hV]
    ring
  have hleftext : ∀ {τ : ℝ}, τ ∈ Icc (π / 2) (3 * π / 2) → ∀ h : 3 / 2 - τ / π ∈ Icc (0 : ℝ) 1,
      diskExtension u (Complex.exp (τ * Complex.I)) = (pB.trans pC) ⟨_, h⟩ := fun {τ} _ h => by
    rw [hext (z := WhitneyPath.strip (⟨_, h⟩, 0)) (by
      rw [coe_strip_left]; congr 3; field_simp; ring), (hbd _).2]
  have hl1 : IsBoundaryLift c u (π / 2) π (V 1) := by
    refine ⟨fun k => by simp only [hV]; fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π ∈ Icc (1 / 2 : ℝ) 1 :=
      ⟨by rw [le_div_iff₀ hπ]; linarith [hτ.1], by rw [div_le_iff₀ hπ]; linarith [hτ.2]⟩
    rw [hleftext ⟨hτ.1, by linarith [hτ.2]⟩ ⟨by linarith [h1.2], by linarith [h1.1]⟩,
      Path.trans_apply]
    rcases h1.2.eq_or_lt with e | e
    · rw [dif_pos (show 3 / 2 - τ / π ≤ 1 / 2 by linarith),
        show (⟨2 * (3 / 2 - τ / π), _⟩ : I) = 1 from Subtype.ext (by
          simp only [Icc.coe_one]; linarith), pB.target, ← hec]
      refine congrArg _ (funext fun k => congrArg (c k) (congrArg Circle.exp ?_))
      simp only [hV, e]
      ring
    · rw [dif_neg (show ¬ (3 / 2 - τ / π ≤ 1 / 2) by linarith)]
      refine congrArg _ (funext fun k => congrArg (c k) (congrArg Circle.exp ?_))
      simp only [hV, unitInterval.coe_symm_eq]
      ring
  have hl2 : IsBoundaryLift b u π (3 * π / 2) (V 2) := by
    refine ⟨fun k => by simp only [hV]; fun_prop, fun τ hτ => ?_⟩
    have h1 : τ / π ∈ Icc (1 : ℝ) (3 / 2) :=
      ⟨by rw [le_div_iff₀ hπ]; linarith [hτ.1], by rw [div_le_iff₀ hπ]; linarith [hτ.2]⟩
    rw [hleftext ⟨by linarith [hτ.1], hτ.2⟩ ⟨by linarith [h1.2], by linarith [h1.1]⟩,
      Path.trans_apply, dif_pos (show 3 / 2 - τ / π ≤ 1 / 2 by linarith [h1.1])]
    refine congrArg _ (funext fun k => congrArg (b k) (congrArg Circle.exp ?_))
    simp only [hV, unitInterval.coe_symm_eq]
    ring
  have hlift : ∀ i < 3, IsBoundaryLift (Polygon.triangleFamilies a b c i) u
      (Polygon.triangleTimes i) (Polygon.triangleTimes (i + 1)) (V i) := fun i hi => by
    match i, hi with
    | 0, _ => exact hl0
    | 1, _ => exact hl1
    | 2, _ => exact hl2
  obtain ⟨f, -, -, -, -, -, -, hconst, hmult, -, -, -, -⟩ :=
    exists_triangle_edges ha hb hc (Quot.mk _ ⟨u, hW⟩)
  have hjump : ∀ i₀ < 3, ∀ k θ, (∀ i < 3, i ≠ i₀ → ∀ j,
      Polygon.triangleFamilies a b c i₀ k (Circle.exp θ) ∉
        range (Polygon.triangleFamilies a b c i j)) →
      HasJump f (Polygon.triangleFamilies a b c i₀ k) θ
        (crossCount θ (V i₀ k (Polygon.triangleTimes i₀))
          (V i₀ k (Polygon.triangleTimes (i₀ + 1)))) := fun i₀ hi₀ k θ h =>
    hasJump_polygon (m := 3) (by omega) Polygon.triangleTimes_le Polygon.triangleTimes_three
      (fun i hi => match i, hi with
        | 0, _ => ha
        | 1, _ => hc
        | 2, _ => hb) hlift
      (fun w hw => by
        have h₁ : ∀ k, w ∉ range (a k) := fun k => hw 0 (by omega) k
        have h₂ : ∀ k, w ∉ range (b k) := fun k => hw 2 (by omega) k
        have h₃ : ∀ k, w ∉ range (c k) := fun k => hw 1 (by omega) k
        exact (isTriangleMultiplicity_mk_iff h₁ h₂ h₃ hW).1 ((hmult w
          (fun hm => (mem_iUnion.1 hm).elim h₁) (fun hm => (mem_iUnion.1 hm).elim h₂)
          (fun hm => (mem_iUnion.1 hm).elim h₃) _).2 rfl))
      hi₀ k θ h
  have hend : ∀ k, V 0 k (-(π / 2)) = sa k ∧ V 0 k (π / 2) = ea k ∧ V 1 k (π / 2) = sc k ∧
      V 1 k π = ec k ∧ V 2 k π = sb k ∧ V 2 k (3 * π / 2) = eb k := fun k => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hV] <;> field_simp <;> ring
  refine ⟨_, f, hconst, hmult, ⟨hsa, hea, fun k θ h => ?_⟩, ⟨hsc, hec, fun k θ h => ?_⟩,
    ⟨hsb, heb, fun k θ h => ?_⟩⟩
  · obtain ⟨e₁, e₂, -⟩ := hend k
    rw [← e₁, ← e₂]
    refine hjump 0 (by omega) k θ fun i hi hne j hj => ?_
    match i, hi, hne with
    | 1, _, _ => exact h (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
    | 2, _, _ => exact h (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
  · obtain ⟨-, -, e₁, e₂, -⟩ := hend k
    rw [← e₁, ← e₂]
    refine hjump 1 (by omega) k θ fun i hi hne j hj => ?_
    match i, hi, hne with
    | 0, _, _ => exact h (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
    | 2, _, _ => exact h (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
  · obtain ⟨-, -, -, -, e₁, e₂⟩ := hend k
    rw [← e₁, ← e₂]
    refine hjump 2 (by omega) k θ fun i hi hne j hj => ?_
    match i, hi, hne with
    | 0, _, _ => exact h (Or.inl (mem_iUnion.2 ⟨j, hj⟩))
    | 1, _, _ => exact h (Or.inr (mem_iUnion.2 ⟨j, hj⟩))
    | 2, _, h' => exact absurd rfl h'

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
