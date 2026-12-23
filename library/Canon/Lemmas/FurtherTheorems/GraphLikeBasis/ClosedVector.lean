/-
Flat vectors of surfaces without points are the vectors of products in the skein algebra.
-/
import Canon.Lemmas.Checks.PointStateSpace.HandlebodySkeins
import Canon.Lemmas.FurtherTheory.GraphLike.Link
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatLinks
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatProduct
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LoopElements
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RoundedProduct
import Canon.Lemmas.FurtherNotions.TransverseEnds.DirectedLinks
import Canon.Lemmas.Skein.ProjectiveSpace.GeneralPosition
import Canon.Lemmas.Skein.StripGraph.StateUnique
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.FlatPresentation
import Canon.WRT.IntegralLattice

/-!
# Flat vectors without points

A handlebody embedded in the thickened surface `F × ℝ` as a rounded product has the thickened
surface as its inside, and its closed tangles have the vectors of their images as skeins of
`F × ℝ`.  A flat tangle with circles at several levels above a state of a graph is there a product
of the circles and the state.

## Main results

* `FurtherTheorems.GraphLikeBasis.mk_eq_skeinVector`: the vector of a closed tangle is that of its
  skein.
* `FurtherTheorems.GraphLikeBasis.exists_mk_eq_prod`: a closed flat tangle has the vector of a product.
* `FurtherTheorems.GraphLikeBasis.eq_of_isFlatVector`: the vector of a flat tangle over a state.
-/

open scoped Manifold ContDiff
open BordismB WRT WRT.PointStateSpace Set Function Skein

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

universe u

variable {F : Type u} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F]
  [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {p : ℕ} {A : ℂˣ}
  {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ι : F × ℝ → H.toBordismB.carrier}
  {Θ : ℝ → F × ℝ → F × ℝ}

/-- **The vector of a closed tangle is that of its skein.** -/
theorem mk_eq_skeinVector {Φ : SkeinModule H.toBordismB.orientation ℂ A →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)} (hΦ : IsSkeinVectorMap H Φ)
    (hι : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧
      (thickenedOrientation o).Preserves H.toBordismB.orientation ι ∧
      range ι = ((𝓡∂ (2 + 1)).boundary H.toBordismB.carrier)ᶜ)
    (hΘ : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × F × ℝ => Θ p.1 p.2)) (hΘ0 : ∀ q, Θ 0 q = q)
    (hΘb : ∀ u q, Bijective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (Θ u) q))
    (hΘi : ∀ u, Injective (Θ u)) (hκ : ∀ q, κ (ι q) = Θ 1 q)
    {T : Set H.toBordismB.carrier} (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T)
    {n : ℕ} {b : Fin n → ℝ × ℝ → H.toBordismB.carrier} (hb : IsBandFamily (𝓡∂ (2 + 1)) b)
    (hTb : T = bandSet b) {L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L : Set (F × ℝ)) = κ '' T) :
    PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
      Φ (SkeinModule.map (thickenedOrientation o) H.toBordismB.orientation ℂ A ι
        (SkeinModule.mk (thickenedOrientation o) ℂ A L)) := by
  obtain ⟨K, hK⟩ := hb.exists_framedLink_image_eq (j := ι) hι.1.contMDiff
    hι.2.1 (fun x => ((hι.1 x).mfderivToContinuousLinearEquiv (by simp)).bijective) (by
      rw [hι.2.2.2]
      rintro _ ⟨i, s, t, ht, rfl⟩ hx
      exact ((𝓡∂ (2 + 1)).isBoundaryPoint_iff_not_isInteriorPoint _).1 hx (hb.2.2.2.2 i s t ht))
  obtain rfl : T = ι '' K := hTb.trans hK.symm
  rw [← hΦ.apply_map_mk hι.1.contMDiff hι.2.1 hι.2.2.1 K hT]
  refine congrArg (fun x => Φ (SkeinModule.map _ _ _ _ _ x)) (SkeinModule.mk_eq_of_isotopic _ _ _
    (FramedLink.bandIsotopic_of_family (L := K) Θ hΘ (fun u _ => (hΘi u).injOn)
      (fun u _ x _ => (hΘb u x).1) (fun u _ x _ => BoundarylessManifold.isInteriorPoint) ?_
      ?_).isotopic)
  · rw [show Θ 0 = id from funext hΘ0, image_id]
  · rw [hL, image_image]
    exact image_congr fun q _ => hκ q

variable {nV nE g : ℕ} {G : StripGraph F nV nE} {loop : Fin g → Fin nE} {colour : Fin nE → ℕ}
  {D : ∀ e, TemperleyLiebB.Diagram (colour e) (colour e)}
  {Φ : SkeinModule (thickenedOrientation o) ℂ A →ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F] [T2Space F] [IsManifold (𝓡 2) ∞ F] in
/-- A flat link has its bands at constant levels. -/
theorem exists_levels {n : ℕ} {c : Fin n → ℝ × ℝ → F × ℝ} (hc : ∀ i, Continuous (c i)) {t : Set ℝ}
    (ht : t.Finite) (h : bandSet c ⊆ univ ×ˢ t) :
    ∃ h : Fin n → ℝ, (∀ i, h i ∈ t) ∧ ∀ i r t, |t| ≤ 1 → (c i (r, t)).2 = h i := by
  have h0 : |(0 : ℝ)| ≤ 1 := by simp
  have hm : ∀ i r u, |u| ≤ 1 → (c i (r, u)).2 ∈ t := fun i r u hu => (h ⟨i, r, u, hu, rfl⟩).2
  refine ⟨fun i => (c i (0, 0)).2, fun i => hm i 0 0 h0, fun i r u hu => ?_⟩
  exact (isPreconnected_univ.prod (isPreconnected_Icc (a := (-1 : ℝ)) (b := 1))).constant_of_mapsTo
    ht.isDiscrete (f := fun q : ℝ × ℝ => (c i q).2) (continuous_snd.comp (hc i)).continuousOn
    (fun q hq => hm i q.1 q.2 (abs_le.2 hq.2)) (x := (r, u)) (y := (0, 0))
    ⟨mem_univ _, abs_le.1 hu⟩ ⟨mem_univ _, abs_le.1 h0⟩

/-- The element of a loop coloured one is the class of any of its states. -/
theorem eq_mk_of_isColouredSkein_single {e : Fin nE} {x : SkeinAlgebra o ℂ A}
    (hx : G.IsColouredSkein o A (Pi.single e 1) x)
    {D : ∀ e', TemperleyLiebB.Diagram ((Pi.single e 1 : Fin nE → ℕ) e')
      ((Pi.single e 1 : Fin nE → ℕ) e')} {Z : Set F} (hZ : G.IsState (Pi.single e 1) D Z)
    {W : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hW : (W : Set (F × ℝ)) = Z ×ˢ Icc (-1) 1) :
    x = SkeinModule.mk (thickenedOrientation o) ℂ A W := by
  have := fun e' => FurtherTheory.subsingleton_diagram
    (n := (Pi.single e 1 : Fin nE → ℕ) e') (by simp only [Pi.single_apply]; split_ifs <;> norm_num)
  obtain ⟨D', Z', hZ', W', hW', rfl⟩ := exists_isState_of_isColouredSkein_single hx
  exact StripGraph.mk_eq_of_isState o ℂ A hZ' (Subsingleton.elim D D' ▸ hZ) hW' hW

/-- **A closed flat tangle has the vector of a product**: of the curves at the positive levels and
those at level zero. -/
theorem exists_mk_eq_prod (hκs : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ)
    (hκi : Injective κ)
    (hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hΦ : ∀ (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) (n : ℕ)
      (b : Fin n → ℝ × ℝ → H.toBordismB.carrier), IsBandFamily (𝓡∂ (2 + 1)) b → T = bandSet b →
      ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = κ '' T →
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
          Φ (SkeinModule.mk (thickenedOrientation o) ℂ A L))
    {ι' : Type*} {s : Finset ι'} {l : ι' → ℝ} (hl : InjOn l s) (hpos : ∀ q ∈ s, 0 < l q) {C : Set F}
    {Z : ι' → Set F} {T K : Set H.toBordismB.carrier}
    (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) {k : ℕ} (hk : k = 0)
    {ξ : Fin k → ℝ → H.toBordismB.carrier} (hK : Directed.IsRelFramingOf (𝓡∂ (2 + 1)) univ ξ T K)
    (hKC : κ '' K = C ×ˢ {0} ∪ ⋃ q ∈ s, Z q ×ˢ {l q})
    (hflat : κ '' T ⊆ univ ×ˢ insert 0 (l '' s)) :
    ∃ (V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ))
      (W : ι' → FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)),
      (V : Set (F × ℝ)) = C ×ˢ Icc (-1) 1 ∧
      (∀ q ∈ s, (W q : Set (F × ℝ)) = Z q ×ˢ Icc (-1) 1) ∧
      ∀ {R : Type u} [CommRing R] (φ : R →+* SkeinAlgebra o ℂ A) (z : ι' → R),
        (∀ q ∈ s, φ (z q) = SkeinModule.mk (thickenedOrientation o) ℂ A (W q)) →
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ = Φ (φ (∏ q ∈ s, z q) *
          (SkeinModule.mk (thickenedOrientation o) ℂ A V : SkeinAlgebra o ℂ A)) := by
  obtain ⟨-, n', m, b, a, hb, hTb, hKb⟩ := hK
  have hm : IsEmpty (Fin m) := ⟨fun j => (Fin.cast hk (hb.2.2.2.2.2.2.2.1 j).choose).elim0⟩
  have hTb' : T = bandSet b := hTb.trans (union_eq_left.2 fun x ⟨j, _⟩ => isEmptyElim j)
  have hc : IsBandFamily ((𝓡 2).prod 𝓘(ℝ, ℝ)) fun i q => κ (b i q) :=
    hb.1.comp_of_injOn hκs hκi.injOn (fun x _ => hκd x)
      fun x _ => BoundarylessManifold.isInteriorPoint
  have hset : κ '' T = bandSet fun i q => κ (b i q) := by
    rw [hTb']
    exact (bandSet_comp κ b).symm
  obtain ⟨h, hht, hh⟩ := exists_levels (fun i => (hc.1 i).continuous)
    ((s.finite_toSet.image l).insert 0) (hset ▸ hflat)
  -- the middle lines at the single levels
  have hcore : ∀ q, q ∈ κ '' K ↔ ∃ i r, κ (b i (r, 0)) = q := fun q => by
    rw [hKb]
    constructor
    · rintro ⟨_, ⟨i, r, rfl⟩ | ⟨j, -⟩, rfl⟩
      · exact ⟨i, r, rfl⟩
      · exact isEmptyElim j
    · rintro ⟨i, r, rfl⟩
      exact ⟨_, Or.inl ⟨i, r, rfl⟩, rfl⟩
  have hlevel : ∀ (y : ℝ) (B : Set F), (∀ x, (x, y) ∈ κ '' K ↔ x ∈ B) →
      {x | ∃ i r, h i = y ∧ (κ (b i (r, 0))).1 = x} = B := fun y B hB => by
    ext x
    rw [← hB, hcore]
    constructor
    · rintro ⟨i, r, rfl, rfl⟩
      exact ⟨i, r, Prod.ext rfl (hh i r 0 (by simp))⟩
    · rintro ⟨i, r, hq⟩
      exact ⟨i, r, (hh i r 0 (by simp)).symm.trans (congrArg Prod.snd hq), congrArg Prod.fst hq⟩
  have hC0 := hlevel 0 C fun x => by
    rw [hKC]
    refine ⟨?_, fun hx => Or.inl ⟨hx, rfl⟩⟩
    rintro (hx | hx)
    · exact hx.1
    · obtain ⟨q, hq, -, hy⟩ := mem_iUnion₂.1 hx
      exact absurd hy (hpos q hq).ne
  have hZ0 : ∀ q ∈ s, _ := fun q hq => hlevel (l q) (Z q) fun x => by
    rw [hKC]
    refine ⟨?_, fun hx => Or.inr (mem_iUnion₂.2 ⟨q, hq, hx, rfl⟩)⟩
    rintro (hx | hx)
    · exact absurd hx.2 (hpos q hq).ne'
    · obtain ⟨q', hq', hx', hy⟩ := mem_iUnion₂.1 hx
      rwa [hl hq hq' hy]
  obtain ⟨V, hV⟩ := exists_framedLink_of_level hc hh 0
  choose W hW using fun q => exists_framedLink_of_level hc hh (l q)
  have hV' := hV.trans (congrArg (· ×ˢ Icc (-1 : ℝ) 1) hC0)
  have hW' := fun q hq => (hW q).trans (congrArg (· ×ˢ Icc (-1 : ℝ) 1) (hZ0 q hq))
  refine ⟨V, W, hV', hW', fun φ z hz => ?_⟩
  rw [hΦ T hT _ b hb.1 hTb' ⟨bandSet fun i q => κ (b i q), n', _, hc, rfl⟩ hset.symm,
    mk_eq_prod_of_levels φ s hl hpos hW' hz hV' hc hh
      (fun i => (hht i).imp_right fun ⟨q, hq, he⟩ => ⟨q, hq, he.symm⟩) hC0 hZ0 rfl]

/-- **The vector of a flat tangle without points**: a product of circles and a state. -/
theorem eq_of_isFlatVector (hv : ∀ v, (G.halfEdges v).card ≠ 1)
    (hκs : ContMDiff (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ κ) (hκi : Injective κ)
    (hκd : ∀ y, Injective (mfderiv (𝓡∂ (2 + 1)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) κ y))
    (hΦ : ∀ (T : Set H.toBordismB.carrier)
      (hT : (BandedPoints.empty S).IsTangle H.toBordismB.outCollar T) (n : ℕ)
      (b : Fin n → ℝ × ℝ → H.toBordismB.carrier), IsBandFamily (𝓡∂ (2 + 1)) b → T = bandSet b →
      ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = κ '' T →
        PointStateSpace.mk p A ⟨⟨E, inferInstance⟩, H, T, hT⟩ =
          Φ (SkeinModule.mk (thickenedOrientation o) ℂ A L))
    {R : Type u} [CommRing R] (φ : R →+* SkeinAlgebra o ℂ A) {z : Fin g → R}
    (hz : ∀ i, G.IsColouredSkein o A (Pi.single (loop i) 1) (φ (z i))) {C₀ : Set F}
    (hC₀ : G.IsState colour D C₀) {V : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hV : (V : Set (F × ℝ)) = C₀ ×ˢ Icc (-1) 1) {n : Fin g → ℕ} {s : Finset (Σ i, Fin (n i))}
    {w : PointStateSpace p A (BandedPoints.empty S)} (hw : IsFlatVector G loop H κ colour D s w) :
    w = Φ (φ (∏ q ∈ s, z q.1) *
      (SkeinModule.mk (thickenedOrientation o) ℂ A V : SkeinAlgebra o ℂ A)) := by
  obtain ⟨C, Z, l, T, K, hT, hC, hZ, hl, hK, hKC, hflat, rfl⟩ := hw
  obtain ⟨V', W, hV', hW, hmk⟩ := exists_mk_eq_prod (p := p) (Φ := Φ) hκs hκi hκd hΦ hl
    (fun q hq => (hZ q hq).1) hT (by simp [BandedPoints.strandCount, BandedPoints.empty])
    hK.directed hKC hflat
  rw [hmk φ (fun q => z q.1) fun q hq => ?_, StripGraph.mk_eq_of_isState o ℂ A
    ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).1 hC) hC₀ hV' hV]
  obtain ⟨-, D', hD'⟩ := hZ q hq
  exact eq_mk_of_isColouredSkein_single (hz q.1)
    ((FurtherTheory.GraphPoints.isTangleState_iff_isState hv _ _ _).1 hD') (hW q hq)

end FurtherTheorems.GraphLikeBasis
