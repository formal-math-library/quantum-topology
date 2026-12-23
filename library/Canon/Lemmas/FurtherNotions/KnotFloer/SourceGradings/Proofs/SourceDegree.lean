/-
The gradings of a marked diagram counted from the top are those of the source.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Degree.Proofs.Grading
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.AbsoluteDegree
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.ChernDifference
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.DegreeDifference

/-!
# The gradings of a marked diagram are those of the source

On a marked diagram of the knot of a link, half the value of the first Chern class of the relative
`Spin^c` structure of a generator on the capped Seifert surface is half the difference of its
degrees for the two basepoints.  So the Maslov and Alexander gradings, counted from the top, are the
absolute degree and half this value.  The relative structure does not depend on the closest
generator.

## Main results

* `FurtherNotions.KnotFloer.HasRelativeClass.unique`: a generator has one relative structure.
* `FurtherNotions.KnotFloer.hasSourceGrading_iff`: the gradings of the source as degrees.
* `FurtherNotions.KnotFloer.holdsForGenericPath_isGrading_iff_source`: gradings counted from the top.
-/

open scoped Manifold ContDiff
open Set Function HeegaardFloer FloerAnalysis Manifold3 FloerTheory.AbsoluteGrading
open FloerAnalysis.AnalyticBridge (pointed)

noncomputable section

namespace FurtherNotions.KnotFloer

/-- A diffeomorphism carries the tuples of points on a family of circles to those on the image
circles. -/
theorem exists_tuples_carried {S S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace S'] [ChartedSpace ℂ S'] (e : S ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ S') {n n' : ℕ}
    (hn : n = n') :
    ∃ F : C(SymmetricProductSpace S n, SymmetricProductSpace S' n'),
      (∀ v, SymmetricProductSpace.points (F v) = (SymmetricProductSpace.points v).map e) ∧
      ∀ {a : Fin n → Circle → S} {a' : Fin n' → Circle → S'}, Pairwise (Disjoint on range ∘ a) →
        Pairwise (Disjoint on range ∘ a') → (range fun i => range (e ∘ a i)) = range (range ∘ a') →
          MapsTo F (torus (range ∘ a)) (torus (range ∘ a')) := by
  subst hn
  have hF : ∀ p : Fin n → S, SymFamily.symmetricMap e (SymmetricProductSpace.mk p) =
      SymmetricProductSpace.mk (e ∘ p) := SymFamily.symmetricMap_mk e
  refine ⟨SymFamily.symmetricMap e, fun v => ?_, fun {a a'} ha ha' h => ?_⟩
  · obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective v
    rw [hF, SymmetricProductSpace.points_mk, SymmetricProductSpace.points_mk, Multiset.map_coe,
      List.map_ofFn]
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨τ, hτ⟩ := exists_equiv_of_circles ha' (fun i j hij => by
      show Disjoint (range (e ∘ a i)) (range (e ∘ a j))
      rw [range_comp, range_comp]
      exact disjoint_image_of_injective e.injective (ha hij)) h
    rw [hF]
    refine ⟨e ∘ p ∘ τ.symm, fun k => ?_, (SymmetricProductSpace.mk_eq_mk_iff _ _).2 ⟨τ, ?_⟩⟩
    · have h := hτ (τ.symm k)
      rw [τ.apply_symm_apply] at h
      rw [comp_apply (f := range), ← h, range_comp]
      exact mem_image_of_mem _ (hp _)
    · ext k
      simp

variable {Y₀ : Type} [TopologicalSpace Y₀] [T2Space Y₀]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y₀] [IsManifold (𝓡 3) ∞ Y₀]
  {o₀ : Manifold.Orientation (𝓡 3) Y₀} {D₀ : AnalyticDiagram o₀} {Y : Type} [TopologicalSpace Y]
  [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {c : Fin (D.genus + 1 - 1) → Circle → D.Surface} {e : D.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D₀.Surface}
  {P : Y₀ → ℤ}

/-- The points of the tori of the lower circles and of the circles of the surgery are carried to the
generators of the zero surgery. -/
theorem IsZeroSurgery.exists_tuples_carried (hZ : IsZeroSurgery D z c D₀ e P) :
    ∃ F : C(D.SymProduct, D₀.SymProduct),
      (∀ v, SymmetricProductSpace.points (F v) = (SymmetricProductSpace.points v).map e) ∧
      MapsTo F (torus (range ∘ D.lower)) (torus (range ∘ D₀.lower)) ∧
        MapsTo F (torus (range ∘ c)) (torus (range ∘ D₀.upper)) := by
  obtain ⟨i, j, h⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨-, ha, -, hc, -⟩ := h.isTwoHandleTriple.1.1
  obtain ⟨-, ha', hc', -⟩ := FloerTheory.GradingAgreement.isAttachingFamily_diagram D₀
  obtain ⟨τ, -⟩ := exists_equiv_of_circles ha'.2.1 (fun i j hij => by
    show Disjoint (range (e ∘ D.lower i)) (range (e ∘ D.lower j))
    rw [range_comp, range_comp]
    exact disjoint_image_of_injective e.injective (ha.2.1 hij)) hZ.hasSameLowerHalf.2.1
  obtain ⟨F, hF, hFT⟩ := KnotFloer.exists_tuples_carried e (Fin.equiv_iff_eq.1 ⟨τ⟩)
  exact ⟨F, hF, hFT ha.2.1 ha'.2.1 hZ.hasSameLowerHalf.2.1, hFT hc.2.1 hc'.2.1 hZ.range_upper⟩

variable [CompactSpace Y₀]

/-- **The relative structure is unique**: all closest generators of a generator have the same
`Spin^c` structure of the zero surgery. -/
theorem HasRelativeClass.unique (hZ : IsZeroSurgery D z c D₀ e P) {x : D.Generator}
    {s s' : Manifold.VectorFieldClass (𝓡 3) Y₀} (hs : HasRelativeClass D z c D₀ e x s)
    (hs' : HasRelativeClass D z c D₀ e x s') : s = s' := by
  obtain ⟨v, g, hv, hvg, hg⟩ := hs
  obtain ⟨v', g', hv', hvg', hg'⟩ := hs'
  obtain ⟨i, j, h⟩ := hZ.isZeroSurgeryTriple
  obtain ⟨F, hF, hFa, hFc⟩ := hZ.exists_tuples_carried
  obtain ⟨φ⟩ := h.nonempty_whitneyClass hv hv'
  obtain ⟨⟨u, hu⟩, -⟩ := Quot.exists_rep φ
  exact SpinClass.eq_of_mem_spinGenerators_of_whitneyClass D₀ hg hg' (Quot.mk _ ⟨F.comp u,
    MaslovTransport.isWhitneyDisk_comp F hFa hFc (SymmetricProductSpace.ext ((hF v).trans hvg))
      (SymmetricProductSpace.ext ((hF v').trans hvg')) hu⟩)

variable [CompactSpace Y] {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)} {δ : PointedDegree}
  {deg : DegreeFamily}

/-- **The relative structure and the two degrees.**  The first Chern class of the relative structure
of a torsion generator is on the capped Seifert surface the difference of its degrees for the two
basepoints. -/
theorem exists_hasRelativeClass_iff (hZ : IsZeroSurgery D z c D₀ e P) (hA₀ : D₀.IsAdmissible)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hd : 0 < D.genus + 1 - 1)
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (hδ : IsMoveDegree δ)
    (htwo : HasTwoHandleLaw δ) {x : D.Generator} (hx : IsTorsionAt (pointed D hd) x) (i : ℤ) :
    (∃ s, HasRelativeClass D z c D₀ e x s ∧ HasChernPairing o₀ D₀.lowerBody D₀.upperBody
        (fun i => D₀.inclusion ∘ D₀.lower i) (fun i => D₀.inclusion ∘ D₀.upper i) P s (2 * i)) ↔
      δ (pointed D hd) x - δ ((pointed D hd).atPoint rfl hz) x = 2 * i := by
  have key : ∀ s, HasRelativeClass D z c D₀ e x s → ∃ k : ℤ,
      HasChernPairing o₀ D₀.lowerBody D₀.upperBody (fun i => D₀.inclusion ∘ D₀.lower i)
        (fun i => D₀.inclusion ∘ D₀.upper i) P s k ∧
      δ (pointed D hd) x - δ ((pointed D hd).atPoint rfl hz) x = k := fun s hs => by
    obtain ⟨v, g, hv, -⟩ := id hs
    obtain ⟨θ, y, ψ, n, n', hθ, -, hy, hn, hn', h⟩ :=
      hZ.exists_triangleClass hA₀ hK hd hz hδ htwo hx hv
    exact ⟨_, hs.hasChernPairing hZ hθ hn hn' hy, by rw [h]; push_cast; rfl⟩
  constructor
  · rintro ⟨s, hs, hi⟩
    obtain ⟨k, hk, h⟩ := key s hs
    rw [h, SpinAdmissible.hasChernPairing_unique D₀.isDiagram.isPointed hk hi]
    push_cast
    rfl
  · intro h
    obtain ⟨v, hvT, hv⟩ := hZ.exists_isClosest x
    obtain ⟨F, hF, hFa, hFc⟩ := hZ.exists_tuples_carried
    have := D₀.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
    obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D₀
      ⟨F v, hFa hvT.1, hFc hvT.2⟩
    have hs' : HasRelativeClass D z c D₀ e x s := ⟨v, _, hv, (hF v).symm, hs⟩
    obtain ⟨k, hk, h'⟩ := key s hs'
    obtain rfl : k = 2 * i := by exact_mod_cast h'.symm.trans h
    exact ⟨s, hs', hk⟩

/-- **The gradings of the source as degrees.** -/
theorem hasSourceGrading_iff (hdeg : IsAbsoluteGrading deg) (hZ : IsZeroSurgery D z c D₀ e P)
    (hA₀ : D₀.IsAdmissible) (hK : IsKnotification o K (Manifold.sphereOrientation 3) L)
    (hd : 0 < D.genus + 1 - 1) (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
    (hδ : IsMoveDegree δ) (htwo : HasTwoHandleLaw δ) (hone : HasOneHandleLaw δ) {q : ℚ} {i : ℤ}
    {x : D.Generator} :
    HasSourceGrading deg D z c D₀ e P q i x ↔
      (∃ t, HasTorsionChernClass o t ∧ x ∈ D.spinGenerators t) ∧ δ (pointed D hd) x = q ∧
        δ (pointed D hd) x - δ ((pointed D hd).atPoint rfl hz) x = 2 * i := by
  refine and_congr_right fun ⟨t, ht, hx⟩ => ?_
  have htor := isTorsionAt_of_mem_spinGenerators ht D hd hx
  rw [eq_of_isAbsoluteGrading hd hδ htwo hone hdeg ht hx,
    exists_hasRelativeClass_iff hZ hA₀ hK hd hz hδ htwo htor]

/-- **The gradings counted from the top are those of the source**: on a marked admissible diagram of
the knot of a link with `m + 1` components, `M` and `A` are the Maslov and Alexander gradings
counted from the top exactly when `M + m / 2` is the absolute degree and `A` is half the value of
the first Chern class of the relative `Spin^c` structure on the capped Seifert surface. -/
theorem holdsForGenericPath_isGrading_iff_source (hdeg : IsAbsoluteGrading deg)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hA : D.IsAdmissible)
    (hA₀ : D₀.IsAdmissible)
    (hD : IsKnotDiagram D.genus 1 D.lowerBody D.upperBody (fun i => D.inclusion ∘ D.lower i)
      (fun i => D.inclusion ∘ D.upper i) (fun _ => D.inclusion D.basepoint)
      (fun _ => D.inclusion z) K) (hZ : IsZeroSurgery D z c D₀ e P) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A ↔
        ∀ x, HasSourceGrading deg D z c D₀ e P (M x + m / 2) (A x) x := by
  obtain ⟨δ, hδ, htwo, hone⟩ := exists_isMoveDegree
  obtain ⟨i, -⟩ := hZ.isZeroSurgeryTriple
  have hd := Fin.pos i
  refine AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_isGrading_iff_absolute hd hδ htwo hone hdeg hK hA hD) fun J hJ M A =>
      (hJ M A).trans (forall_congr' fun x => ?_)
  rw [hasSourceGrading_iff hdeg hZ hA₀ hK hd (mem_offCurves_of_isKnotDiagram hD) hδ htwo hone]
  refine and_congr_right fun ⟨t, ht, hx⟩ => ?_
  rw [eq_of_isAbsoluteGrading hd hδ htwo hone hdeg ht hx]
  refine and_congr_right fun h => ?_
  rw [h]
  constructor <;> intro h' <;> linarith

end FurtherNotions.KnotFloer

end
