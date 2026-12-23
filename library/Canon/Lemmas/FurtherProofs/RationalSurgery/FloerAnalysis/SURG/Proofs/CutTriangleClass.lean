/-
The class of the product of the triangles cut off by a falling curve in a multi-diagram.
-/
import Canon.Lemmas.FloerAnalysis.HS.SmallTriangles
import Canon.Lemmas.FloerAnalysis.HS.TopTriangleList
import Canon.Lemmas.FloerAnalysis.SURG.Plus.Jumps
import Canon.Lemmas.FloerAnalysis.TRI.Assembly
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.CutTriangle

/-!
# The class of a cut triangle

In a multi-diagram three of whose families are those of a cut position let the test points be
the basepoints, which lie outside the triangles, and the points off all circles outside the
triangles.  The product triangle counts at a point off the three families the periods of the point
in the triangles, so its class vanishes at the test points, and for the complex structure it is
the only triangle in such a class.  When no periodic domain of the three families is non-negative
outside the triangles except zero, every class without basepoints that has a triangle for any
family of structures has the multiplicities of the product.

## Main definitions

* `FloerAnalysis.Surgery.WindingFrame.cutTestPoints`: the test points.
* `FloerAnalysis.Surgery.WindingFrame.IsRigidOutside`: no domain outside the triangles.

## Main results

* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.hasMultiplicity_product`: the periods.
* `FloerAnalysis.Surgery.WindingFrame.IsCutPosition.exists_singleton`: one triangle at the complex
  structure.
* `FloerAnalysis.Surgery.WindingFrame.IsRigidOutside.multiplicity_eq`: the classes of triangles.
-/

open scoped Manifold ContDiff Topology Real
open Set Function Filter Metric HeegaardFloer Manifold3 SymmetricProductSpace

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery
open _root_.FloerAnalysis.Isotopy (mem_bandStrip)

section Product

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {B : Fin d → Circle → S} {σ : Fin d → Circle} {C : ℝ → ℝ}
  {L θ : ℝ} {Ψ : Fin d → ℂ → ℝ × ℝ} {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

omit [Nonempty S] in
/-- **The multiplicity of the product.**  At a point off the three families whose periods in the
triangles are the points `P` over the band `i` it is their number. -/
theorem IsCutPosition.hasMultiplicity_product (_hP : F.IsCutPosition B σ C L θ)
    (hΨ : ∀ j, F.IsCutPiece σ C L θ j (Ψ j))
    (hu : ∀ z, u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z))
    {x y v : SymmetricProductSpace S d}
    (hW : IsWhitneyTriangle (torus (range ∘ F.lower)) (torus (range ∘ B)) (torus (range ∘ F.core))
      x y v u)
    {p : S} (hpl : p ∉ circleSet F.lower) (hpw : p ∉ circleSet B) (hpc : p ∉ circleSet F.core)
    (i : Fin d) (P : Finset (ℝ × ℝ))
    (hP : ∀ q, (q ∈ F.cutRegion σ C L θ i ∧ F.band i q = p) ↔ q ∈ P)
    (hother : ∀ j, j ≠ i → p ∉ F.band j '' F.cutRegion σ C L θ j) :
    HasMultiplicity SymmetricProductSpace.mk p u P.card := by
  classical
  choose g hg hgq using fun q : ↥P => (hΨ i).bijOn.surjOn ((hP q).2 q.2).1
  have hginj : Injective g := fun q q' h => Subtype.ext (by rw [← hgq q, h, hgq q'])
  have hext : ∀ {z : ℂ}, z ∈ closedBall (0 : ℂ) 1 →
      diskExtension u z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) := fun {z} hz => by
    simp [diskExtension, hz, hu]
  have hball : ∀ {z : ℂ} {j : Fin d}, z ∈ closedBall (0 : ℂ) 1 → F.band j (Ψ j z) = p →
      ‖z‖ < 1 := by
    intro z j hz he
    refine (mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn => ?_
    have hpt : p ∈ points (u ⟨z, hz⟩) := by
      rw [hu]
      exact mem_points_mk.2 ⟨j, he⟩
    rcases le_total 0 z.re with hre | hre
    · exact hpl (mem_circleSet_of_mem_torus (hW.2.2.2.1 ⟨z, hz⟩ hn hre) hpt)
    rcases le_total z.im 0 with him | him
    · exact hpw (mem_circleSet_of_mem_torus (hW.2.2.2.2.1 ⟨z, hz⟩ hn hre him) hpt)
    · exact hpc (mem_circleSet_of_mem_torus (hW.2.2.2.2.2 ⟨z, hz⟩ hn hre him) hpt)
  have honly : ∀ {z : ℂ} {j : Fin d}, z ∈ closedBall (0 : ℂ) 1 → F.band j (Ψ j z) = p →
      j = i ∧ ∃ q : ↥P, g q = z := by
    intro z j hz he
    have hm := (hΨ j).bijOn.mapsTo hz
    obtain rfl : j = i := by
      by_contra hne
      exact hother j hne ⟨_, hm, he⟩
    refine ⟨rfl, ⟨_, (hP _).1 ⟨hm, he⟩⟩, (hΨ j).bijOn.injOn (hg _) hz (hgq _)⟩
  refine ⟨Finset.univ.image g, fun _ => 1, fun z hz => ?_, fun z hz => ?_, ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨q, hq, j, hj⟩
      rw [hext hz] at hq
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff q _).1 hq
      exact (honly hz (j := π'.symm j) (by
        simpa using (congrFun hπ (π'.symm j)).trans (by simp [hj]))).2
    · rintro ⟨q, rfl⟩
      exact ⟨_, (hext (hg q)).symm, i, by rw [hgq]; exact ((hP q).2 q.2).2⟩
  · obtain ⟨q, -, rfl⟩ := Finset.mem_image.1 hz
    have hzp : F.band i (Ψ i (g q)) = p := by rw [hgq]; exact ((hP q).2 q.2).2
    have hlt := hball (hg q) hzp
    refine ⟨hlt, fun r hr => ?_, F.band i ∘ Ψ i,
      (ContinuousLinearMap.toSpanSingleton ℂ
        (deriv (fun w => chartAt ℂ p (F.band i (Ψ i w))) (g q))).restrictScalars ℝ,
      hzp, ((hΨ i).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)).continuousAt, ?_, ?_,
      Or.inl rfl, ?_⟩
    · rw [hext (hg q)] at hr
      obtain ⟨π', hπ⟩ := (mk_eq_mk_iff r _).1 hr
      refine ⟨π' i, ?_, fun l hl => ?_⟩
      · simpa using (congrFun hπ i).symm.trans hzp
      · have hl' : F.band (π'.symm l) (Ψ (π'.symm l) (g q)) = p := by
          simpa [hl] using congrFun hπ (π'.symm l)
        rw [← (honly (hg q) hl').1, π'.apply_symm_apply]
    · filter_upwards [closedBall_mem_nhds_of_mem (mem_ball_zero_iff.2 hlt)] with w hw
      exact ⟨_, (hext hw).symm, i, rfl⟩
    · have hd : DifferentiableAt ℂ (fun w => chartAt ℂ p (F.band i (Ψ i w))) (g q) := by
        have h1 : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (chartAt ℂ p) ((F.band i ∘ Ψ i) (g q)) :=
          mdifferentiableAt_atlas (chart_mem_atlas ℂ p)
            ((show (F.band i ∘ Ψ i) (g q) = p from hzp) ▸ mem_chart_source ℂ p)
        exact mdifferentiableAt_iff_differentiableAt.1
          (h1.comp (g q) ((hΨ i).mdifferentiableAt _ (mem_ball_zero_iff.2 hlt)))
      exact hd.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    · rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
      exact Complex.normSq_pos.2 (hzp ▸ (hΨ i).deriv_ne_zero _ (mem_ball_zero_iff.2 hlt))
  · simp [Finset.card_image_of_injective _ hginj]

end Product

section Diagram

variable {N : ℕ} {M : MultiDiagram N} (F : WindingFrame M.Surface M.d) (σ : Fin M.d → Circle)
  (C : ℝ → ℝ) (L θ : ℝ)

/-- The points in no triangle. -/
def cutOutside : Set M.Surface :=
  (⋃ j, F.band j '' F.cutRegion σ C L θ j)ᶜ

/-- *The test points*: the basepoints and the points off the circles outside the triangles. -/
def cutTestPoints : Set M.Surface :=
  range M.w ∪ (F.cutOutside σ C L θ ∩ (⋃ i, ⋃ c, range (M.curve i c))ᶜ)

/-- *No domain outside the triangles*: a multi-periodic domain with one value on every region of
the families `i`, `j`, `l` that is non-negative outside the triangles vanishes. -/
def IsRigidOutside (i j l : Fin N) : Prop :=
  ∀ φ : M.Surface → ℤ, M.IsMultiPeriodicDomain φ →
    (∀ p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface),
      ∀ q ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface),
        q ∈ connectedComponentIn
          (circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l))ᶜ p →
        φ q = φ p) →
    (∀ p ∈ F.cutOutside σ C L θ, p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) → 0 ≤ φ p) →
    ∀ p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface), φ p = 0

variable {F σ C L θ} {i j l : Fin N} (hP : F.IsCutPosition (M.curve j) σ C L θ)
  (hi : M.curve i = F.lower) (hl : M.curve l = F.core)
  (hw : ∀ k m, M.w k ∉ F.band m '' F.cutRegion σ C L θ m)
  {x : M.Generator i j} {y : M.Generator j l} {v : M.Generator i l}
  (hx : x.1 = SymmetricProductSpace.mk fun m =>
    F.band m (F.cutLevel σ L m, F.cutHeight σ L θ m))
  (hy : y.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutVertex C m, 0))
  (hv : v.1 = SymmetricProductSpace.mk fun m => F.band m (F.cutLevel σ L m, 0))

include hP in
/-- The points outside the triangles form an open set. -/
theorem IsCutPosition.isOpen_cutOutside : IsOpen (F.cutOutside σ C L θ) := by
  have : T2Space M.Surface := F.isOfType.t2Space
  exact (isClosed_iUnion_of_finite fun m => (hP.isCompact_image m).isClosed).isOpen_compl

include hw in
/-- The test points are off the circles and outside the triangles. -/
theorem cutTestPoints_subset {p : M.Surface} (hp : p ∈ F.cutTestPoints σ C L θ) :
    p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) ∧ p ∈ F.cutOutside σ C L θ := by
  rcases hp with ⟨m, rfl⟩ | hp
  · exact ⟨M.w_notMem_familySet m, fun h => (mem_iUnion.1 h).elim fun k hk => hw m k hk⟩
  · exact ⟨hp.2, hp.1⟩

include hi hl in
/-- A point off all circles is off the three families. -/
theorem notMem_three_families {p : M.Surface}
    (hp : p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface)) :
    p ∉ circleSet F.lower ∧ p ∉ circleSet (M.curve j) ∧ p ∉ circleSet F.core :=
  ⟨fun h => hp (mem_iUnion.2 ⟨i, hi ▸ h⟩), fun h => hp (mem_iUnion.2 ⟨j, h⟩),
    fun h => hp (mem_iUnion.2 ⟨l, hl ▸ h⟩)⟩

include hP hi hl hx hy hv in
/-- **The product triangle** is a triangle of the complex structure in a class whose
multiplicities are those of the product and zero outside the triangles. -/
theorem IsCutPosition.exists_class :
    ∃ (ψ₀ : M.TriClass x y v) (u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d))
      (Ψ : Fin M.d → ℂ → ℝ × ℝ),
      (∀ m, F.IsCutPiece σ C L θ m (Ψ m)) ∧
      (∀ z, u₀ z = SymmetricProductSpace.mk fun m => F.band m (Ψ m z)) ∧
      u₀ ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ₀ ∧
      (∀ p n, HasMultiplicity SymmetricProductSpace.mk p u₀ n →
        IsTriangleMultiplicity p ψ₀ n) ∧
      ∀ p ∈ F.cutOutside σ C L θ, p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) →
        IsTriangleMultiplicity p ψ₀ 0 := by
  choose Ψ hΨ using hP.exists_piece
  obtain ⟨u, hu, hhol, hW⟩ := hP.exists_product hΨ
  have hW' : IsWhitneyTriangle (torus (range ∘ M.curve i)) (torus (range ∘ M.curve j))
      (torus (range ∘ M.curve l)) x.1 y.1 v.1 u := by
    rw [hx, hy, hv, hi, hl]
    exact hW
  refine ⟨Quot.mk _ ⟨u, hW'⟩, u, Ψ, hΨ, hu, ⟨hW', rfl, hhol.1, fun z hz => hhol.2 z hz⟩,
    fun p n hn => ⟨u, hW', rfl, hn⟩, fun p hp hpc => ⟨u, hW', rfl, ?_⟩⟩
  obtain ⟨h1, h2, h3⟩ := notMem_three_families hi hl hpc
  simpa using hP.hasMultiplicity_product hΨ hu hW h1 h2 h3 F.μ ∅
    (fun q => ⟨fun h => (hp (mem_iUnion.2 ⟨F.μ, q, h.1, h.2⟩)).elim,
      fun h => absurd h (Finset.notMem_empty q)⟩)
    fun m _ hm => hp (mem_iUnion.2 ⟨m, hm⟩)

include hP hi hl hw hx hy hv in
/-- **Only the product.**  A triangle of the complex structure in a class that vanishes at the
test points is the product triangle. -/
theorem IsCutPosition.eq_product_of_zero {Ψ : Fin M.d → ℂ → ℝ × ℝ}
    (hΨ : ∀ m, F.IsCutPiece σ C L θ m (Ψ m))
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)} {ψ : M.TriClass x y v}
    (hψ : ∀ p ∈ F.cutTestPoints σ C L θ, IsTriangleMultiplicity p ψ 0)
    (hwm : w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ)
    (z : closedBall (0 : ℂ) 1) :
    w z = SymmetricProductSpace.mk fun m => F.band m (Ψ m z) := by
  have hD : (⋃ m, F.band m '' F.cutRegion σ C L θ m)ᶜ ⊆
      closure (F.cutTestPoints σ C L θ) := fun q hq =>
    closure_mono subset_union_right ((M.dense_compl_curves.open_subset_closure_inter
      hP.isOpen_cutOutside) hq)
  have hoff : ∀ p ∈ F.cutTestPoints σ C L θ, ∀ k, p ∉ circleSet (M.curve k) := fun p hp k h =>
    (cutTestPoints_subset hw hp).1 (mem_iUnion.2 ⟨k, h⟩)
  have havoid := fun (z : closedBall (0 : ℂ) 1) (_ : ‖(z : ℂ)‖ < 1) p
    (hp : p ∈ F.cutTestPoints σ C L θ) =>
    notMem_points_of_multiplicity_zero (D := F.cutTestPoints σ C L θ)
      (fun p hp => hoff p hp i) (fun p hp => hoff p hp j) (fun p hp => hoff p hp l) hψ hwm z hp
  obtain ⟨h, -, hsm, hhol⟩ := hwm
  rw [hx, hy, hv, hi, hl] at h
  exact hP.eq_product hΨ h ⟨hsm, hhol⟩ hD havoid z

include hP hi hl hw hx hy hv in
/-- **One triangle at the complex structure.**  In the classes that vanish at the test points the
triangles of the complex structure are the product triangle alone. -/
theorem IsCutPosition.exists_singleton :
    ∃ u₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d),
      {w | ∃ ψ : M.TriClass x y v,
        (∀ p ∈ F.cutTestPoints σ C L θ, IsTriangleMultiplicity p ψ 0) ∧
        w ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) (fun _ => StandardDisk.smulI 0) ψ} = {u₀} := by
  obtain ⟨ψ₀, u₀, Ψ, hΨ, hu, hu₀, -, hO⟩ := hP.exists_class hi hl hx hy hv
  refine ⟨u₀, eq_singleton_iff_unique_mem.2 ⟨⟨ψ₀, fun p hp => ?_, hu₀⟩, fun w hwm => ?_⟩⟩
  · exact hO p (cutTestPoints_subset hw hp).2 (cutTestPoints_subset hw hp).1
  obtain ⟨ψ, hψ, hwm⟩ := hwm
  exact ContinuousMap.ext fun z =>
    (hP.eq_product_of_zero hi hl hw hx hy hv hΨ hψ hwm z).trans (hu z).symm

include hw in
/-- A class that is non-negative outside the triangles and free of basepoints has the
multiplicities of a class that vanishes there, when no domain lies outside. -/
theorem IsRigidOutside.iff_of_nonneg (hrig : F.IsRigidOutside σ C L θ i j l) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) {ψ₀ ψ : M.TriClass x y v}
    (h₀ : ∀ p ∈ F.cutOutside σ C L θ, p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) →
      IsTriangleMultiplicity p ψ₀ 0)
    (hψ : IsWFreeTriangle M.w ψ)
    (hnn : ∀ p ∈ F.cutOutside σ C L θ, p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) →
      ∀ n, IsTriangleMultiplicity p ψ n → 0 ≤ n)
    {p : M.Surface} (hp : p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface)) (n : ℤ) :
    IsTriangleMultiplicity p ψ n ↔ IsTriangleMultiplicity p ψ₀ n := by
  have hψ₀ : IsWFreeTriangle M.w ψ₀ := M.isWFreeTriangle_of_zero fun m =>
    h₀ _ (cutTestPoints_subset hw (Or.inl ⟨m, rfl⟩)).2 (M.w_notMem_familySet m)
  obtain ⟨N', hN', hm'⟩ := M.exists_triangleDomain hij hjl hil ψ hψ
  obtain ⟨N₀, hN₀, hm₀⟩ := M.exists_triangleDomain hij hjl hil ψ₀ hψ₀
  have hconst : ∀ (φ : M.TriClass x y v) (g : M.Surface → ℤ),
      (∀ q ∉ (⋃ k, familySet M.curve k), ∀ m, IsTriangleMultiplicity q φ m ↔ m = g q) →
      ∀ q ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface),
      ∀ r ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface),
        r ∈ connectedComponentIn
          (circleSet (M.curve i) ∪ circleSet (M.curve j) ∪ circleSet (M.curve l))ᶜ q →
        g r = g q := by
    intro φ g hg q hq r hr hqr
    obtain ⟨f, hf, hfm⟩ := Plus.exists_triangleDomain (M.isCurveFamily_curve i)
      (M.isCurveFamily_curve j) (M.isCurveFamily_curve l) φ
    have key : ∀ s ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface), g s = f s := fun s hs =>
      (hfm s (fun h => hs (mem_iUnion.2 ⟨i, h⟩)) (fun h => hs (mem_iUnion.2 ⟨j, h⟩))
        (fun h => hs (mem_iUnion.2 ⟨l, h⟩)) _).1 ((hg s hs _).2 rfl)
    rw [key q hq, key r hr]
    exact Plus.constant_of_isTriangleDomain hf q
      (by
        rintro ((h | h) | h)
        exacts [hq (mem_iUnion.2 ⟨i, h⟩), hq (mem_iUnion.2 ⟨j, h⟩), hq (mem_iUnion.2 ⟨l, h⟩)])
      r hqr
  have hzero := hrig _ (M.isMultiPeriodicDomain_sub hN' hN₀)
    (fun q hq r hr hqr => by rw [hconst ψ N' hm' q hq r hr hqr, hconst ψ₀ N₀ hm₀ q hq r hr hqr])
    (fun q hqO hq => by
      rw [show N₀ q = 0 from ((hm₀ q hq 0).1 (h₀ q hqO hq)).symm, sub_zero]
      exact hnn q hqO hq _ ((hm' q hq _).2 rfl)) p hp
  rw [hm' p hp, hm₀ p hp, sub_eq_zero.1 hzero]

include hw in
/-- **The classes of triangles.**  Every class free of basepoints with a triangle of a family of
structures has the multiplicities of a class that vanishes outside the triangles. -/
theorem IsRigidOutside.multiplicity_eq (hrig : F.IsRigidOutside σ C L θ i j l) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (Δ : MultiAnalyticData M)
    {Jab Jbc Jac : ℝ → ∀ x : SymmetricProductSpace M.Surface M.d,
      TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin M.d → ℂ) x}
    {T : ℝ} {K : M.FamilyOn}
    (hfam : IsTriangleFamily (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric Jab Jbc Jac T K)
    {ψ₀ ψ : M.TriClass x y v}
    (h₀ : ∀ p ∈ F.cutOutside σ C L θ, p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface) →
      IsTriangleMultiplicity p ψ₀ 0)
    (hψ : IsWFreeTriangle M.w ψ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace M.Surface M.d)}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin M.d → ℂ) K ψ)
    {p : M.Surface} (hp : p ∉ (⋃ k, ⋃ c, range (M.curve k c) : Set M.Surface)) (n : ℤ) :
    IsTriangleMultiplicity p ψ n ↔ IsTriangleMultiplicity p ψ₀ n := by
  obtain ⟨f, -, -, hnn, hf⟩ := HS.exists_nonneg_domain_of_mem_moduli Δ hfam hψ hu
  refine hrig.iff_of_nonneg hw hij hjl hil h₀ hψ (fun q _ hq m hm => ?_) hp n
  have hoff : ∀ k, q ∉ circleSet (M.curve k) := fun k h => hq (mem_iUnion.2 ⟨k, h⟩)
  rw [(hf q (hoff i) (hoff j) (hoff l) m).1 hm]
  exact hnn q ⟨⟨trivial, fun h => h.elim (hoff i) (hoff j)⟩, hoff l⟩

end Diagram

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery.WindingFrame

end
