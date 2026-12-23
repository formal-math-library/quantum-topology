/-
The graph-like basis of a surface with one coloured point.
-/
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.LevelCollar
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchConnected
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchExists
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.ArchSite
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLattice
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.DoorLevels
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.FusedStates
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.LollipopMaps
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.NoPoint
import Canon.Lemmas.Manifold3.HandlebodyInteriorConnected

/-!
# One coloured point

The graph-like vectors of a surface with one coloured point are a basis of its lattice.  A handle
beyond the point gives a surface without points, whose graph-like basis consists of the images of
the vectors for all colours of the point under the maps of the loops round the new hole.

## Main results

* `FurtherTheorems.GraphLikeBasis.exists_basis_of_count_eq_one`
-/

open scoped Manifold ContDiff
open BordismB hiding cylinder
open Function GilmerMasbaum FurtherNotions.PointAction Set WRT WRT.PointStateSpace
open FurtherNotions.QuantumAction (cylinder)

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

/-- **Graph-like vectors at all colours of one point** are bases, if the collar is horizontal along
the rim. -/
theorem IsFlatPresentation.exists_basis_recolour {p : ℕ} (hp : p.Prime) (hp₅ : 5 ≤ p) {A : ℂˣ}
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) {g : ℕ}
    {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] {o : Manifold.Orientation (𝓡 2) F} {nV nE : ℕ}
    {G : Skein.StripGraph F nV nE} {loop : Fin g → Fin nE} (hG : IsGraphLikeTree G loop)
    {S E : ExtendedSurface} [IsEmpty E.surface.carrier] {P : BandedPoints S}
    {H : ExtendedBordismB E S} (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    {κ : H.toBordismB.carrier → F × ℝ} {point : Fin nV → ℕ}
    (hκ : IsFlatPresentation G o point P H κ) (hP : P.count = 1)
    (hlev : ∃ d : ℝ, 0 < d ∧ ∀ q : EuclideanHalfSpace 1 × S.surface.carrier,
      Manifold.halfLineCoord q.1 < d →
      |(κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2| < d →
        (κ (H.toBordismB.outCollar q)).2 =
          (κ (H.toBordismB.outCollar (Manifold.halfLineMk 0, q.2))).2)
    {c : ℕ} (hc : c < (p - 1) / 2) :
    ∃ b : Module.Basis (lollipopColourings G loop p fun _ => 2 * c) (integralRing p A)
        (connectedLattice p A (P.recolour fun _ => 2 * c)),
      ∀ σ : lollipopColourings G loop p fun _ => 2 * c, IsFlatGraphVector G loop H κ σ
        (b σ : PointStateSpace p A (P.recolour fun _ => 2 * c)) := by
  classical
  have hpm : p = 2 * ((p - 1) / 2) + 1 := by
    obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
    omega
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨i⟩ : Nonempty (Fin P.count) := ⟨⟨0, by omega⟩⟩
  have hPi : ∀ l, l = i := fun l => Fin.ext (by omega)
  have hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles g)) :=
    hG.elim (fun h => h.1) fun ⟨h, h', _⟩ => h ▸ h'
  obtain ⟨ρ, hρ, hr, hρc, h0⟩ := hκ.range_eq
  obtain ⟨a⟩ := hκ.exists_arch hlev i hρ hr hρc h0
  obtain ⟨h, hh, hs⟩ := hκ.exists_isArchSite hP i hρ hr h0 a.isRimChart a.rim_eq
  obtain ⟨θ, τ, Ψ, hθ, hθτ, hΨ, hΨ2, hΨθ, hg, hΦ, hτ⟩ := a.isDoorChart.exists_standard hP a.isGluing
  obtain ⟨Y, j₁, j₂, hj⟩ := ExtendedBordismB.exists_extendedGluing H a.inner
  obtain ⟨κ', h₁, h₂, hκ', hY⟩ := a.exists_isFlatPresentation hF hκ hs hj
  have hl := isLoopAdded_holeGraph hs
  have hG' : IsGraphLikeTree (holeGraph hs) (addLoop loop) :=
    have h := isClosedLollipopTree_holeGraph hs o hG hρ hρc h0
    .inl ⟨h.1, h.2.1, h.2.2.isLollipopShape⟩
  obtain ⟨b', hb'⟩ := exists_basis_of_count_eq_zero p hp hp₅ A hA (g + 1) (by omega)
    (punctured (a.plane (3, 0))) (o.restrictOpens _) (holeGraph hs) (addLoop loop) hG' a.surface E
    (.empty a.surface) Y hY κ' (fun _ => 0) hκ' rfl
  obtain ⟨hGt, hg0⟩ := hG.isLollipopTree_and_pos hl.card_eq_one_iff
  obtain ⟨e, he⟩ := hl.exists_equiv_lollipopColourings
    (fun i => (hG.loops.2 i true).symm) p
  have hcol : ∀ c : ℕ, update P.colour i (c + c) = fun _ => 2 * c := fun c => funext fun l => by
    rw [hPi l, update_self, two_mul]
  have hκc : ∀ c, IsFlatPresentation G o (fun _ => 2 * c)
      (P.recolour (update P.colour i (c + c))) H κ := fun c =>
    hκ.recolour fun l _ _ _ _ => (congrFun (hcol c) l).symm
  have h3 : 3 ≤ p := by omega
  choose R T W hW hR hT hflat using fun c : Fin ((p - 1) / 2) =>
    a.exists_lollipops h3 hA hP hθ hθτ hΨ hΨθ hg hΦ hτ hs hG (hκc c) hj hκ' hY h₁ h₂
  choose x hx hx' using fun (c : Fin ((p - 1) / 2))
    (σ : lollipopColourings G loop p fun _ => 2 * (c : ℕ)) =>
    exists_isFlatGraphVector_loopMap (κ' := κ') (t := fun D₀ D n => throughMap h3 hA
      ((hW c D₀ D n).isThrough hg)) hG hg0 hl (hκc c) (hflat c) σ.2
  have : ConnectedSpace S.surface.carrier :=
    (isOfType_of_handlebody H.toBordismB hH).connectedSpace
  have : ConnectedSpace Y.toBordismB.carrier := by
    obtain ⟨e⟩ := hY
    have := isPathConnected_iff_pathConnectedSpace.1 (Manifold3.isPathConnected_handlebody (g + 1))
    exact e.symm.surjective.connectedSpace e.symm.continuous
  have hX : IsConnected {q : F × ℝ | q.2 ^ 2 * a.den q.1 ≤ a.num q.1} := by
    have hc : Continuous fun w => (((κ' w).1 : F), (κ' w).2) :=
      (continuous_subtype_val.comp hκ'.contMDiff.continuous.fst).prodMk
        hκ'.contMDiff.continuous.snd
    convert isConnected_range hc
    rw [a.range_union, ← image_univ (f := fun w => (((κ' w).1 : F), (κ' w).2)), ← hj.1.range_union,
      image_union, ← range_comp, ← range_comp, ← range_comp]
    exact congrArg₂ (· ∪ ·) (congrArg range (funext fun w => (h₁ w).symm))
      (congrArg range (funext fun w => (h₂ w).symm))
  have : ConnectedSpace F := by
    obtain ⟨e⟩ := hF
    have hd : IsConnected (interior (Manifold3.discWithHoles g)) :=
      ⟨⟨_, (e hX.nonempty.some.1).2⟩, Manifold3.isPreconnected_interior_discWithHoles g⟩
    have := isConnected_iff_connectedSpace.1 hd
    exact e.symm.surjective.connectedSpace e.symm.continuous
  obtain ⟨hTc, hDc, hCc⟩ := a.connectedSpace hr hX
  obtain ⟨disc, hdisc, hdi, hdΦ⟩ := a.exists_disc
  have hspan := fun c => span_range_toState_eq hpm (by omega) h3 hA hP hg hΦ le_rfl hτ hdisc hdi
    (fun q => (hΨ2 (a.chart q)).symm ▸ hdΦ q) (R := R) (fun c E => hR c (fun j hj =>
      isUnit_chebyshevS hp (hp.odd_of_ne_two (by omega)) hA rfl (by omega)) E)
    hW hT (b := fun k => (b' k : PointStateSpace p A (.empty a.surface)))
    ?_ (I := fun c => lollipopColourings G loop p fun _ => 2 * (c : ℕ)) (fun c σ j => e ⟨c, σ, j⟩)
    (fun k => ?_) (x := x) (fun c σ j => ?_) c
  · have key : ∀ c : ℕ, ∃ v : lollipopColourings G loop p (fun _ => 2 * c) →
        PointStateSpace p A (P.recolour fun _ => 2 * c), c < (p - 1) / 2 →
        (∀ σ : lollipopColourings G loop p fun _ => 2 * c, IsFlatGraphVector G loop H κ σ (v σ)) ∧
          Submodule.span (integralRing p A) (range v) =
            connectedLattice p A (P.recolour fun _ => 2 * c) := fun c => by
      by_cases hc : c < (p - 1) / 2
      · rw [← hcol c]
        exact ⟨_, fun _ => ⟨hx ⟨c, hc⟩, hspan ⟨c, hc⟩⟩⟩
      · exact ⟨0, fun h => (hc h).elim⟩
    choose v hv using key
    obtain ⟨b, hb⟩ := exists_basis_of_span_eq hp hp₅ hA hP H hH Y hY b' e
      (fun c hc => (hv c hc).2) hc
    exact ⟨b, fun σ => hb σ ▸ (hv c hc).1 σ⟩
  · have h := congrArg (Submodule.map (Submodule.subtype _)) b'.span_eq
    rwa [Submodule.map_span, ← range_comp, Submodule.map_top, Submodule.range_subtype] at h
  · obtain ⟨⟨c, σ, j⟩, rfl⟩ := e.surjective k
    exact ⟨c, σ, j, rfl⟩
  · exact ((hb' _ _).1 (he c σ j ▸ hx' c σ j)).symm

/-- **The graph-like basis of a surface with one coloured point.** -/
theorem exists_basis_of_count_eq_one (p : ℕ) (hp : p.Prime) (hp₅ : 5 ≤ p) (A : ℂˣ)
    (hA : IsPrimitiveRoot (A : ℂ) (2 * p)) (g : ℕ)
    (F : Type) [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
    [IsManifold (𝓡 2) ∞ F] (o : Manifold.Orientation (𝓡 2) F)
    {nV nE : ℕ} (G : Skein.StripGraph F nV nE) (loop : Fin g → Fin nE)
    (hG : IsGraphLikeTree G loop)
    (S E : ExtendedSurface) [IsEmpty E.surface.carrier] (P : BandedPoints S)
    (hP : ∀ i, P.colour i + 2 ≤ p) (hs : Even (∑ i, P.colour i)) (H : ExtendedBordismB E S)
    (hH : Nonempty (H.toBordismB.carrier ≃ₜ Manifold3.handlebody g))
    (κ : H.toBordismB.carrier → F × ℝ) (point : Fin nV → ℕ)
    (hκ : IsFlatPresentation G o point P H κ) (h1 : P.count = 1) :
    ∃ b : Module.Basis (lollipopColourings G loop p point) (integralRing p A)
        (connectedLattice p A P),
      ∀ (σ : lollipopColourings G loop p point) (v : PointStateSpace p A P),
        IsFlatGraphVector G loop H κ σ v ↔ v = b σ := by
  obtain ⟨H', κ', hκ', ⟨f⟩, hlev, hflat⟩ := hκ.exists_levelCollar (g := g)
  obtain ⟨i⟩ : Nonempty (Fin P.count) := ⟨⟨0, by omega⟩⟩
  have hPi : ∀ l, l = i := fun l => Fin.ext (by omega)
  have hu := hasUniqueValues (by omega) hA
  rw [Fintype.sum_eq_single i fun l h => (h (hPi l)).elim] at hs
  obtain ⟨c, hc⟩ := hs
  have hcol : (fun _ => 2 * c) = P.colour := funext fun l => by rw [hPi l, hc, two_mul]
  obtain ⟨h, hh, hpt, -⟩ := hκ.ends i
  have hset : lollipopColourings G loop p point = lollipopColourings G loop p fun _ => 2 * c :=
    lollipopColourings_congr fun v hv => by
      rw [(hκ.card_halfEdges_eq_one_iff h1 hh v).1 hv, hpt, hc, two_mul]
  have key := hκ'.exists_basis_recolour hp hp₅ hA hG (hH.map f.trans) h1 hlev (c := c) (by
    have := hP i
    obtain ⟨m, rfl⟩ := hp.odd_of_ne_two (by omega)
    omega)
  rw [← hset, hcol] at key
  obtain ⟨b, hb⟩ := key
  have hiff : ∀ σ (v : PointStateSpace p A P),
      IsFlatGraphVector G loop H' κ' σ v ↔ IsFlatGraphVector G loop H κ σ v := fun σ v =>
    exists_congr fun w => and_congr_left' (forall₂_congr fun D s => hflat hu)
  exact ⟨b, fun σ v => ⟨fun h => ((hiff σ v).2 h).unique hu hG hκ' σ.2 (hb σ),
    fun h => h ▸ (hiff σ _).1 (hb σ)⟩⟩

end FurtherTheorems.GraphLikeBasis

end
