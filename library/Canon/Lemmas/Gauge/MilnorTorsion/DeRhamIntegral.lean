/-
The comparison of forms and cochains of a triangulation of class `C¹` is integration.
-/
import Canon.Lemmas.Gauge.MilnorTorsion.DeRhamIso
import Canon.Lemmas.Gauge.MilnorTorsion.FrameZigzag

/-!
# The cochain of integrals of a form

A form with values in the Lie algebra has integrals over the simplices of a triangulation of class
`C¹`, one for every function of an orthonormal parallel frame over the simplex.  By Stokes' formula
the integrals of a covariant derivative are the coboundary of the integrals of the form.  For a
closed form the cochain of integrals, up to the sign `(-1) ^ (q (q + 1) / 2)`, corresponds to the
form.

## Main definitions and results

* `Gauge.IsReidemeisterTorsion.integralCochain I B e η`: the cochain of integrals.
* `Gauge.IsReidemeisterTorsion.integralCochain_covariantExtDeriv`: Stokes' formula.
* `Gauge.IsReidemeisterTorsion.isDeRhamCocycle_integralCochain`: the comparison is integration.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Manifold.DeRhamPeriods

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] {G : Submonoid 𝔸}
  {r q : ℕ} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {e : Finset (Fin T.numVertices) → Fin r → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}

variable (I B e) in
open Classical in
/-- The cochain of the integrals of the coordinates of a form over the simplices. -/
def integralCochain (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸)
    (t : Finset (Fin T.numVertices)) (j : Fin r) : ℝ :=
  if ht : t ∈ T.complex.faces ∧ t.card = q + 1 then
    simplexIntegral I (⟨t, ht⟩ : T.Simplex q) (frameCoord B (e t j) η) else 0

/-- The value at a simplex. -/
theorem integralCochain_apply (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸) (s : T.Simplex q)
    (j : Fin r) : integralCochain I B e η s.1 j = simplexIntegral I s (frameCoord B (e s.1 j) η) :=
  dif_pos s.2

omit [ChartedSpace H M] in
/-- A sum over the vertices of a simplex with the signs of their positions. -/
theorem sum_vertices_eq (s : T.Simplex q) (F : Fin T.numVertices → ℝ) :
    ∑ v ∈ s.1, (-1 : ℝ) ^ (s.1.filter (· < v)).card * F v =
      ∑ i : Fin (q + 1), (-1 : ℝ) ^ (i : ℕ) * F (s.vertex i) := by
  have h : s.1 = Finset.univ.map s.vertex.toEmbedding :=
    (Finset.map_orderEmbOfFin_univ s.1 s.2.2).symm
  have hc : ∀ i, (s.1.filter (· < s.vertex i)).card = i := fun i => by
    rw [h, Finset.filter_map, Finset.card_map]
    simp [Finset.filter_gt_eq_Iio]
  conv_lhs => rw [Finset.sum_congr h fun _ _ => rfl]
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun i _ => by rw [← hc i]; rfl

omit [ChartedSpace H M] in
/-- A closed simplex lies in the union of the open stars of its vertices. -/
theorem range_toSingular_subset (s : T.Simplex q) :
    range s.toSingular ⊆ ⋃ v ∈ s.1, openStarB T {v} := fun x hx => by
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T x
  exact mem_iUnion₂.2 ⟨v, by_contra fun h => notMem_openStar_of_mem_range s hx h hv, hv⟩

variable [IsManifold I ∞ M] [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless]
  {A : Connection I M G} (hT : T.IsOfClass I 1) (hA : HasLocalFrames A B r)
  (hFS : IsFrameSystem A B T e g)
include hA hFS

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] [I.Boundaryless] hA in
/-- The integral over a simplex in the extended functions. -/
theorem IsFrameSystem.integralCochain_eq (η : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸)
    (s : T.Simplex q) (i : Fin r) : integralCochain I B e η s.1 i =
      simplexIntegral I s (frameCoord B (simplexFrame e g s.1 i) η) := by
  rw [integralCochain_apply]
  refine simplexIntegral_congr s fun x _ hx => ?_
  ext v
  rw [frameCoord_apply, frameCoord_apply, hFS.simplexFrame_self (mem_faces.2 s.2.1) hx]

omit [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M] in
/-- The coordinates of a form in the extended functions of a simplex are smooth near the closed
simplex. -/
theorem contDiffWithinAt_frameCoord_simplexFrame {ξ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸}
    (hξ : IsLieForm G univ ξ) {n : ℕ} (s : T.Simplex n) (i : Fin r) :
    ∀ x ∈ ⋃ v ∈ s.1, openStarB T {v}, ContDiffWithinAt ℝ ∞
      (Manifold.formInChartB I x (frameCoord B (simplexFrame e g s.1 i) ξ)) (range I)
      (extChartAt I x x) := fun x hx => by
  obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.1 hx
  exact (hFS.isLieForm_frameCoord_simplexFrame (mem_faces.2 s.2.1)
    (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty v) Subset.rfl i hA
    (isOpen_openStar T _) (hξ.mono (subset_univ _)) x hxv).1

include hT

/-- The integral over a face of the coordinates in the extended functions of a simplex. -/
theorem simplexIntegral_frameCoord_simplexFrame
    {ξ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸} (hξ : IsLieForm G univ ξ) {n : ℕ}
    (s : T.Simplex n) (t : T.Simplex q) (hts : t.1 ⊆ s.1) (i : Fin r) :
    simplexIntegral I t (frameCoord B (simplexFrame e g s.1 i) ξ) =
      ∑ j, g t.1 s.1 i j * integralCochain I B e ξ t.1 j := by
  have ht := mem_faces.2 t.2.1
  have hs := mem_faces.2 s.2.1
  have hne := nonempty_of_mem_faces ht
  simp_rw [hFS.integralCochain_eq]
  rw [← simplexIntegral_sum_smul hT t (isOpen_biUnion fun v _ => isOpen_openStar T {v})
    (range_toSingular_subset t) Finset.univ _ fun j _ =>
      contDiffWithinAt_frameCoord_simplexFrame hA hFS hξ t j]
  refine simplexIntegral_congr t fun x _ hx => ?_
  ext v
  simp [frameCoord_apply, hFS.simplexFrame_eq hs hts hne hx, hFS.simplexFrame_self ht hx,
    Finset.sum_apply, LinearMap.sum_apply]

/-- **Stokes' formula**: the integrals of a covariant derivative are the coboundary of the
integrals of the form. -/
theorem integralCochain_covariantExtDeriv {ξ : (x : M) → TangentSpace I x [⋀^Fin q]→L[ℝ] 𝔸}
    (hξ : IsLieForm G univ ξ) (s : T.Simplex (q + 1)) (i : Fin r) :
    integralCochain I B e (A.covariantExtDeriv ξ) s.1 i =
      frameCoboundary g (integralCochain I B e ξ) s.1 i := by
  have hs := mem_faces.2 s.2.1
  rw [integralCochain_apply]
  have h1 : ∀ x ∈ range s.toSingular, x ∈ openStarB T s.1 →
      frameCoord B (e s.1 i) (A.covariantExtDeriv ξ) x =
        Manifold.extDeriv I (frameCoord B (simplexFrame e g s.1 i) ξ) x := fun x _ hx => by
    rw [hFS.extDeriv_frameCoord_simplexFrame hs Subset.rfl (nonempty_of_mem_faces hs) Subset.rfl i
      hA (isOpen_openStar T _) (hξ.mono (subset_univ _)) hx]
    ext v
    rw [frameCoord_apply, frameCoord_apply, hFS.simplexFrame_self hs hx]
  rw [simplexIntegral_congr s h1, simplexIntegral_extDeriv hT s
    (isOpen_biUnion fun v _ => isOpen_openStar T {v}) (range_toSingular_subset s)
    (contDiffWithinAt_frameCoord_simplexFrame hA hFS hξ s i), frameCoboundary,
    sum_vertices_eq s fun v =>
      ∑ j, g (s.1.erase v) s.1 i j * integralCochain I B e ξ (s.1.erase v) j]
  exact Finset.sum_congr rfl fun k _ => congrArg _
    (simplexIntegral_frameCoord_simplexFrame hT hA hFS hξ s (s.face k) (Finset.erase_subset _ _) i)

/-- **The comparison of forms and cochains is integration**, up to the sign
`(-1) ^ (q (q + 1) / 2)`. -/
theorem isDeRhamCocycle_integralCochain (η : LinearMap.ker (A.covariantExtDerivLinear q)) :
    IsDeRhamCocycle A T e q 0 (fun _ => η.1.1)
      ((-1 : ℝ) ^ (q * (q + 1) / 2) • integralCochain I B e η.1.1) := by
  obtain ⟨w, hc⟩ := exists_cochain hA hFS η
  obtain ⟨⟨η, hη⟩, _⟩ := η
  dsimp only at hc ⊢
  set c := cochainExt (faces T) q w
  rcases q with _ | q
  · refine hc.congr (fun _ _ _ _ => rfl) fun s hs hsc => ?_
    funext i
    have hsx := hc s hs (by omega)
    rw [Nat.zero_mul, Nat.zero_div, pow_zero, one_smul]
    refine ((integralCochain_apply η ⟨s, mem_faces.1 hs, hsc⟩ i).trans
      ((simplexIntegral_congr _ fun x _ hx => ?_).trans (simplexIntegral_zero_form _ (c s i)))).symm
    ext v
    rw [frameCoord_apply, Subsingleton.elim v 0, hsx x hx]
    exact bilin_sum_smul ((hFS.1 s hs).2.2 x hx) (c s) i
  have hcoc : ∀ t ∈ faces T, t.card = q + 1 + 0 + 2 → frameCoboundary g c t = 0 :=
    frameCoboundary_eq_zero_of_cocycle (p := q + 1) (q := 0) hFS (fun s hs x _ => by
      rw [cechSum_const_eq_zero η hs]
      rfl) hc
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate (I := I) isClosed_univ
    (fun v : Fin T.numVertices => openStarB T {v}) (fun v => isOpen_openStar T _)
    (fun x _ => Set.mem_iUnion.2 (exists_mem_openStar_singleton T x))
  have hsum : ∀ x, ∑ w, ρ w x = 1 := fun x => by
    rw [← finsum_eq_sum_of_fintype]
    exact ρ.sum_eq_one (mem_univ x)
  have hsm : ∀ w, ContMDiff I 𝓘(ℝ, ℝ) ∞ (ρ w) := fun w => (ρ w).contMDiff
  set ζ := frameZigzag A (fun w => ρ w) (frameForm e c) (q + 1)
  set κ := formHomotopy (fun w => ρ w) ζ ∅
  have hκ : IsLieForm G univ κ := by
    rw [← openStarB_empty T]
    exact (isStarFamily_frameZigzag hA hFS hsm hρ c (q + 1) 0).formHomotopy hsm hρ ∅ rfl
  have hκζ : ∀ v, ∀ x ∈ openStarB T {v}, κ x = ζ {v} x := fun v x hx => by
    have h := cechSum_formHomotopy hsum hρ (fun u hu z hz =>
      cechSum_frameZigzag (p := q + 1) (m := 0) hA hFS hsm hρ hsum hcoc hu hz)
        (Finset.card_singleton v) hx
    simpa [cechSum, Finset.filter_singleton] using h
  have hκc : IsDeRhamCocycle A T e (q + 1) 0 (fun _ => κ) c :=
    (isDeRhamCocycle_frameZigzag (p := q + 1) (m := 0) hA hFS hsm hρ hsum hcoc).congr
      (fun s hs x hx => by
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.1 hs
        exact (hκζ v x hx).symm) fun _ _ _ => rfl
  obtain ⟨ξ, hξ, hξd⟩ := exists_covariantExtDeriv_eq_of_frameCoboundary hA hFS (η := η - κ) (c := 0)
    (b := 0) ((hc.add (hκc.smul (-1))).congr (fun _ _ x _ => by simp [sub_eq_add_neg])
      fun _ _ _ => by simp) fun t _ _ => by funext i; simp [frameCoboundary]
  have hint : ∀ (s : T.Simplex (q + 1)) i, integralCochain I B e η s.1 i =
      (-1 : ℝ) ^ ((q + 1) * (q + 1 + 1) / 2) * c s.1 i +
        frameCoboundary g (integralCochain I B e ξ) s.1 i := fun s i => by
    have hs := mem_faces.2 s.2.1
    have hU := isOpen_biUnion fun v (_ : v ∈ s.1) => isOpen_openStar T {v}
    have hκs : simplexIntegral I s (frameCoord B (simplexFrame e g s.1 i) κ) =
        c s.1 i * (-1 : ℝ) ^ ((q + 1) * (q + 1 + 1) / 2) := by
      have hv : s.vertex 0 ∈ s.1 := Finset.orderEmbOfFin_mem _ _ _
      have h := simplexIntegral_simplexForm hT hsm hsum hρ s.1 (q + 1) s Subset.rfl
        (fun u hu hus => absurd hu hus) (s.vertex 0) hv fun u hu => by
          obtain ⟨j, rfl⟩ : u ∈ range s.vertex := by
            rw [TriangulationB.Simplex.vertex, Finset.range_orderEmbOfFin]
            exact hu
          exact s.vertex.monotone (Fin.zero_le j)
      rw [Finset.sdiff_self, Finset.card_empty, mul_zero, zero_add, insert_empty_eq] at h
      rw [← h, ← simplexIntegral_smul]
      refine simplexIntegral_congr s fun x hx hxs => ?_
      have hxv := openStar_anti T (Finset.singleton_subset_iff.2 hv) hxs
      refine Eq.trans ?_ (frameCoord_frameZigzag hA hFS hsm hρ hs i (q + 1) {s.vertex 0}
        (Finset.singleton_subset_iff.2 hv) (Finset.singleton_nonempty _)
        (by rw [Finset.card_singleton, s.2.2, add_comm]) x hxv fun w hw hxw =>
          notMem_openStar_of_mem_range s hx hw (hρ w hxw))
      ext w
      rw [frameCoord_apply, frameCoord_apply, hκζ _ x hxv]
    rw [← integralCochain_covariantExtDeriv hT hA hFS (isLieForm_of_mem hξ _), hξd, mul_comm, ← hκs]
    rw [hFS.integralCochain_eq, hFS.integralCochain_eq, ← simplexIntegral_add hT s hU
      (range_toSingular_subset s) (contDiffWithinAt_frameCoord_simplexFrame hA hFS hκ s i)
      (contDiffWithinAt_frameCoord_simplexFrame hA hFS ((isLieForm_of_mem hη _).sub hκ) s i)]
    refine simplexIntegral_congr s fun x _ _ => ?_
    ext v
    simp [frameCoord_apply]
  refine (hc.add ((isDeRhamCocycle_zero_frameCoboundary hA hFS q 0 (integralCochain I B e ξ)).smul
    ((-1 : ℝ) ^ ((q + 1) * (q + 1 + 1) / 2)))).congr (fun _ _ x _ => by simp) fun s hs hsc => ?_
  funext i
  have h := hint ⟨s, mem_faces.1 hs, hsc⟩ i
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, mul_add, ← mul_assoc, ← mul_pow]
  norm_num

end IsReidemeisterTorsion

end

end Gauge
