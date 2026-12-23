/-
The complex of a resolution over the vertices.
-/
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.JoinedComplex
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.SignedSuspension
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.FiniteMembers
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Dots.SectionDots
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Planes.VertexBlocks
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.StateBlocks

/-!
# The complex over the vertices

The common points of the lines and of a shifted resolution lie over the vertices, and the discs go
from larger vertices to smaller ones.  So the differential and the dots of a condition on the first
factor have parts over the vertices, which are the differentials and the dots of the pairs there.

## Main definitions

* `SymplecticKhovanov.IsResolved.vertexEquiv`: the common points, sorted by the vertices.
* `SeidelSmith.PointCondition.overPlanes P N`: the condition `P` on the first factor.

## Main results

* `SymplecticKhovanov.IsResolved.isTriangular`: the parts of the differential and the dots.
-/

open Set Metric HeegaardFloer EmbeddedKahler SeidelSmith FloerAnalysis MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace SeidelSmith

/-- The entries of the linear map of a family of numbers. -/
theorem countMap_single_apply {R A B : Type*} [CommRing R] [Finite B] (c : B → A → R) (a : A)
    (b : B) : countMap c (Finsupp.single a 1) b = c b a := by
  classical
  have := Fintype.ofFinite B
  simp [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply, Finsupp.single_apply]

end SeidelSmith

namespace SymplecticKhovanov

attribute [local instance] instChartedSpaceJoined instIsManifoldJoined instIsComplexManifoldJoined

/-- Different choices of axes give different vertices. -/
theorem vertex_injective {N : ℕ} : Function.Injective (vertex (N := N)) := fun S S' h => by
  funext k
  have h1 := congrFun h k
  rw [vertex_apply, vertex_apply, sub_left_inj, corner, corner] at h1
  cases hS : S k <;> cases hS' : S' k <;> simp [hS, hS', Complex.ext_iff] at h1 ⊢

variable {d N : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  {L₀ : Set M} {L : (Fin N → Bool) → Set M} {V : Set (M × (Fin N → ℂ))}

/-- The generators of the complex of a resolution are those over the vertices. -/
def IsResolved.vertexEquiv (hV : IsResolved (d := d) L V) (L₀ : Set M) :
    (Σ S : Fin N → Bool, ↥(L₀ ∩ L S)) ≃ ↥((L₀ ×ˢ antidiagonal N) ∩ shiftPlanes 1 '' V) :=
  .ofBijective (fun x => ⟨(x.2.1, vertex x.1), hV.inter_shift.superset ⟨x.1, rfl, x.2.2⟩⟩) (by
    refine ⟨fun ⟨S, m, hm⟩ ⟨S', m', hm'⟩ h => ?_, fun ⟨p, hp⟩ => ?_⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (congrArg Subtype.val h)
      obtain rfl := vertex_injective h2
      obtain rfl : m = m' := h1
      rfl
    · obtain ⟨S, h1, h2⟩ := hV.inter_shift.subset hp
      exact ⟨⟨S, p.1, h2⟩, Subtype.ext (Prod.ext rfl h1.symm)⟩)

/-- The projection to the first factor is smooth. -/
theorem contMDiff_fst_planes : ContMDiff 𝓘(ℝ, Fin (d + N) → ℂ) 𝓘(ℝ, Fin d → ℂ) ∞
    (Prod.fst : M × (Fin N → ℂ) → M) := contMDiff_fst.comp contMDiff_ofJoined

/-- The condition on the points of the product with `N` planes that the first factor satisfies. -/
abbrev _root_.SeidelSmith.PointCondition.overPlanes (P : PointCondition d M) (N : ℕ) :
    PointCondition (d + N) (M × (Fin N → ℂ)) := P.comap contMDiff_fst_planes

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] {E : Type*} [Norm E]
  {ι : M → E} {R : ℝ} {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M}
  {A : EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {K : Set (M × (Fin N → ℂ))} {e : M × (Fin N → ℂ) → W} {θ : W → W →L[ℝ] ℝ} {gα gβ : W → ℝ}
  {deg : M × (Fin N → ℂ) → ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω M] in
/-- A coherent orientation restricts to every vertex. -/
theorem IsResolved.exists_isRestriction (hV : IsResolved (d := d) L V)
    (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (o : CoherentOrientation
      ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
      (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V)) :
    ∃ o' : ∀ S, CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) L₀ (L S),
      ∀ S, (hV.isCrossedSection hA S).IsRestriction o (o' S) := by
  choose o' ho using fun S => (hV.isCrossedSection (L₀ := L₀) hA S).exists_isRestriction
    (mem_singleton A) hA.isAlmostComplexPath o
  exact ⟨o', ho⟩

/-- **The complex over the vertices.**  The differential and the dots go from every vertex to larger
ones, and their parts over a vertex are those of the pair there. -/
theorem IsResolved.isTriangular (hV : IsResolved (d := d) L V)
    (hr : ∀ S, IsRegularFor J L₀ (L S)) (hA : IsSheared (fun _ => J) (planeShears N ι R) A)
    (hc : IsConfinedPair (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) A e θ gα gβ K)
    (hind : HasIndices A (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V) deg) (F : Type) [Field F]
    {o : CoherentOrientation
      ({A} : Set (EndomorphismPath 𝓘(ℝ, Fin (d + N) → ℂ) (M × (Fin N → ℂ))))
      (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V)}
    {o' : ∀ S, CoherentOrientation ({J} : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M)) L₀ (L S)}
    (ho : ∀ S, (hV.isCrossedSection hA S).IsRestriction o (o' S)) :
    IsTriangular (hV.vertexEquiv L₀) (hV.vertexEquiv L₀) (fun p => deg p) (fun p => deg p) 1
        (signedDifferential F o A) (fun S => signedDifferential F (o' S) J) ∧
      ∀ P : PointCondition d M, (∀ c, IsClosed (P.fibre c)) → ∀ᵐ c : ℂ,
        IsTriangular (hV.vertexEquiv L₀) (hV.vertexEquiv L₀) (fun p => deg p) (fun p => deg p) 2
          ((P.overPlanes N).dot F o A c) (fun S => P.dot F (o' S) J c) := by
  have hAc := hA.isAlmostComplexPath
  have hI := hc.tamedPath.complex.1
  have := hc.finite_inter.to_subtype
  have : ∀ S, Finite ↥(L₀ ∩ L S) := fun S => .of_injective (fun x => hV.vertexEquiv L₀ ⟨S, x⟩)
    ((hV.vertexEquiv L₀).injective.comp sigma_mk_injective)
  have hJ := hA.isAlmostComplexPath_fibre (0 : Fin N → ℂ)
  have hsec := fun S => hV.isCrossedSection (L₀ := L₀) hA S
  have hlin := fun S => fun {x y : M} (φ : WhitneyClass L₀ (L S) x y) (r : StripRep d M)
    (hr : r.IsOver φ) (hl : r.IsLinearization J) => isLinearization_crossedRep hA hr hl
  have hdisc : ∀ S (x y : ↥(L₀ ∩ L S)) u, IsDiscBetween (L₀ ×ˢ antidiagonal N) (shiftPlanes 1 '' V)
      A (x.1, vertex S) (y.1, vertex S) u →
        ∃ w, IsDiscBetween L₀ (L S) J x.1 y w ∧ (fibreInclusion (vertex S)).comp w = u :=
    fun S x y u hu => by
      have h : ∀ z, (u z).2 = vertex S := fun z =>
        funext fun k => (hV.le_of_isDiscBetween hA hu).2 k rfl z
      obtain ⟨w, rfl⟩ : ∃ w : C(closedBall (0 : ℂ) 1, M), (fibreInclusion (vertex S)).comp w = u :=
        ⟨ContinuousMap.fst.comp u, ContinuousMap.ext fun z => Prod.ext rfl (h z).symm⟩
      exact ⟨w, (hV.isDiscBetween_vertex_iff hA).1 hu, rfl⟩
  have hj : ∀ S : Fin N → Bool, Function.Injective (fibreInclusion (M := M) (vertex S)) :=
    fun S _ _ h => congrArg Prod.fst h
  refine ⟨⟨fun x y hxy => ?_, fun S x y => ?_⟩, fun P hP => ?_⟩
  · rw [show signedDifferential F o A = countMap fun x y =>
      (o.signedCount A x y (fun _ => True) : F) from rfl, countMap_single_apply] at hxy
    obtain ⟨O, hO⟩ := nonempty_iff_ne_empty.2
      (mt (signedCount_eq_zero o) fun h => hxy (by rw [h, Int.cast_zero]))
    rw [hind.rigidStrips_eq hAc (Subtype.mem _) (Subtype.mem _)] at hO
    obtain ⟨h1, u, hu, -⟩ := hO
    exact ⟨(hV.le_of_isDiscBetween hA hu).1, eq_add_of_sub_eq' h1⟩
  · refine (countMap_single_apply (fun x y => (o.signedCount A x y (fun _ => True) : F)) _ _).trans
      (Eq.trans (congrArg Int.cast ?_) (countMap_single_apply
        (fun x y => ((o' S).signedCount J x y (fun _ => True) : F)) x y).symm)
    exact ((ho S).signedCount_eq (mem_singleton A) hAc hJ (hj S)
      (hc.finite_rigidStrips_of_hasIndices hind hI ((hsec S).point y).2 ((hsec S).point x).2)
      (hdisc S y x) (fun w hw => (hsec S).mem_rigidStrips_of_comp hAc hJ (hr S) hw (hlin S))
      (hlin S)).symm
  · filter_upwards [hc.ae_finite_rigidMembers hind (P.overPlanes N)
      fun c => (hP c).preimage continuous_fst] with c hfin
    refine ⟨fun x y hxy => ?_, fun S x y => ?_⟩
    · rw [show (P.overPlanes N).dot F o A c = countMap fun x y =>
        ((P.overPlanes N).dotCount o A c x y : F) from rfl, countMap_single_apply] at hxy
      obtain ⟨u, φ, hu, hcut⟩ := PointCondition.nonempty_rigidMembers fun h => hxy (by
        rw [h, Int.cast_zero])
      have h1 := (hind _ (Subtype.mem _) _ (Subtype.mem _) φ u hu.1).2 2 hcut
      exact ⟨(hV.le_of_isDiscBetween hA ((mem_moduliSpace_iff hAc (Subtype.mem _)
        (Subtype.mem _)).1 hu.1).1).1, eq_add_of_sub_eq' h1.symm⟩
    · refine (countMap_single_apply (fun x y => ((P.overPlanes N).dotCount o A c x y : F))
        _ _).trans (Eq.trans (congrArg Int.cast ?_) (countMap_single_apply
          (fun x y => (P.dotCount (o' S) J c x y : F)) x y).symm)
      exact ((ho S).dotCount_eq (mem_singleton A) hAc hJ (hj S) (hr S)
        (.inr (hfin _ ((hsec S).point y).2 _ ((hsec S).point x).2)) (hdisc S y x) (hlin S)).symm

end SymplecticKhovanov
