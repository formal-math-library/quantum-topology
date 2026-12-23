/-
Numbers of triangles along curves of marked surfaces.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Associativity.Proofs.BoundedLevels
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.Proofs.NearbyCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.Proofs.MarkedMulti

/-!
# Triangles on nearby marked surfaces

Along a smooth curve of marked surfaces the symmetric products at times near zero are identified
with that at the time zero.  When the classes of triangles of index zero are bounded, the numbers of
rigid triangles of a regular family at the time zero are those of regular families at nearby times,
for all paths at the vertices near those at the time zero.

## Main definitions

* `FurtherProofs.FloerNaturality.markedPoint`: common points of two tori on a marked surface.
* `FurtherProofs.FloerNaturality.HasBoundedTriangles`: bounded classes of index zero.
* `FurtherProofs.FloerNaturality.NearbyMulti Δ c`: the identifications along the curve `c`.

## Main results

* `FurtherProofs.FloerNaturality.nonempty_nearbyMulti`: they exist.
* `FurtherProofs.FloerNaturality.NearbyMulti.exists_nhds_triangles`: the numbers of triangles.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} (M : MultiDiagram N) (X : MarkedSurface M.Surface)

/-- The common points of the tori of two families, with the complex structure of a marked
surface. -/
def markedPoint (i j : Fin N) : M.Generator i j ≃ (markedMulti M X).Generator i j :=
  (symmetricHomeomorph X.map).toEquiv.subtypeEquiv fun x => by
    show _ ↔ symmetricHomeomorph X.map x ∈ torus (range ∘ fun k => X.map ∘ M.curve i k) ∩
      torus (range ∘ fun k => X.map ∘ M.curve j k)
    rw [torus_image_symmetricHomeomorph, torus_image_symmetricHomeomorph,
      ← image_inter (symmetricHomeomorph X.map).injective,
      (symmetricHomeomorph X.map).injective.mem_set_image]

/-- The paths of endomorphisms on the symmetric product of a marked surface. -/
abbrev MarkedPath {M : MultiDiagram N} (X : MarkedSurface M.Surface) : Type :=
  EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace X.Carrier M.d)

/-- The classes of triangles of index zero between corners in the three sets that are nowhere
negative have bounded multiplicities at the marked points. -/
def HasBoundedTriangles {D : MultiDiagram N} {i j l : Fin N} (Δ : MultiAnalyticData D)
    (G₁ : Set (D.Generator i j)) (G₂ : Set (D.Generator j l)) (G₃ : Set (D.Generator i l)) : Prop :=
  ∃ B : ℕ, ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, ∀ ψ : D.TriClass x y v,
    IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ 0 →
    (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
    ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (B : ℤ)

variable {M} {i j l : Fin N}

/-- Identifications of the symmetric products along a curve of marked surfaces with that at the time
zero, for all times near it. -/
structure NearbyMulti (Δ : MultiAnalyticData M) (c : ℝ → MarkedSurface M.Surface) where
  /-- The times, cut off far from zero. -/
  time : ℝ → ℝ
  /-- The identifications are those of the surfaces off this set. -/
  support : Set (SymmetricProductSpace (c 0).Carrier M.d)
  /-- The identifications. -/
  map : ∀ a, SymmetricProductSpace (c 0).Carrier M.d ≃ₘ^∞⟮𝓘(ℝ, Fin M.d → ℂ), 𝓘(ℝ, Fin M.d → ℂ)⟯
    SymmetricProductSpace (c (time a)).Carrier M.d
  /-- The times depend smoothly on the parameter. -/
  contDiff_time : ContDiff ℝ ∞ time
  /-- Near zero the times are the parameters. -/
  time_eq : ∀ᶠ a in 𝓝 0, time a = a
  /-- The set lies in the open set of the data. -/
  support_subset : support ⊆ (markedMultiData (c 0) Δ).nearDiagonal
  /-- The identifications trivialise the family. -/
  isTrivialisedFamily : IsTrivialisedFamily (T := fun a => (c (time a)).Carrier)
    (fun a => (c 0).map.symm.trans (c (time a)).map) map (markedMultiData (c 0) Δ).metric
    (fun a => (markedMultiData (c (time a)) Δ).metric) univ 0 support

/-- The area form of the carried data is that of the data. -/
theorem metric_markedMultiData (Δ : MultiAnalyticData M) (x : M.Surface) (v w : ℂ) :
    (markedMultiData X Δ).metric.inner (X.map x)
        (Complex.I * (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x v))
        (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) X.map x w) = Δ.metric.inner x (Complex.I * v) w :=
  metric_markedData (D := M.pair _ _ (zero_ne_one_index M)) X (Δ.pairData _ _ _) x v w

variable {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface}

/-- **A smooth curve has such identifications.** -/
theorem nonempty_nearbyMulti (hc : IsSurfaceFamily univ fun t => (c t).map) :
    Nonempty (NearbyMulti Δ c) := by
  have : CompactSpace M.Surface := M.isOfType.compactSpace
  obtain ⟨ε, τ, W, Φ, hε, hτ, hτid, -, hWV, hF⟩ :=
    hc.exists_isTrivialisedFamily isOpen_univ (mem_univ (0 : ℝ))
      (g := fun t => (markedMultiData (c t) Δ).metric)
      (area := fun x v w => Δ.metric.inner x (Complex.I * v) w)
      (fun t _ => isInvariantI_markedMetric (c t) Δ)
      (fun t _ => metric_markedMultiData (c t) Δ)
      (markedMultiData (c 0) Δ).data_conditions.1
      (markedMultiData (c 0) Δ).data_conditions.2.1
  exact ⟨⟨τ, W, Φ, hτ, eventually_of_mem (ball_mem_nhds 0 hε) hτid, hWV, hF⟩⟩

namespace NearbyMulti

variable (T : NearbyMulti Δ c)

/-- The time of the parameter zero is zero. -/
theorem time_zero : T.time 0 = 0 :=
  T.time_eq.self_of_nhds

/-- The open sets of the data correspond. -/
theorem image_nearDiagonal (a : ℝ) : T.map a '' (markedMultiData (c 0) Δ).nearDiagonal =
    (markedMultiData (c (T.time a)) Δ).nearDiagonal :=
  (T.isTrivialisedFamily.isInducedOff T.support_subset (mem_univ a)).image_eq.trans
    (image_image_marking Δ.nearDiagonal (c 0) (c (T.time a)))

/-- At the time zero the surfaces are identified holomorphically. -/
theorem exists_holomorphic : ∃ σ : (c 0).Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (c (T.time 0)).Carrier,
    ∀ x, (c 0).map.symm.trans (c (T.time 0)).map x = σ x := by
  have key : ∀ t (_ : t = 0), ∃ σ : (c 0).Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ (c t).Carrier,
      ∀ x, (c 0).map.symm.trans (c t).map x = σ x := by
    rintro _ rfl
    exact ⟨Diffeomorph.refl _ _ _, fun x => (c 0).map.apply_symm_apply x⟩
  exact key _ T.time_zero

/-- The points of two tori correspond. -/
theorem map_markedPoint (a : ℝ) (i j : Fin N) (x : M.Generator i j) :
    T.map a (markedPoint M (c 0) i j x).1 = (markedPoint M (c (T.time a)) i j x).1 := by
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  have h0 : (markedPoint M (c 0) i j x).1 = SymmetricProductSpace.mk fun k => (c 0).map (q k) :=
    (congrArg (symmetricHomeomorph (c 0).map) hq.symm).trans (symmetricMap_mk (c 0).map q)
  have h1 : (markedPoint M (c (T.time a)) i j x).1 =
      SymmetricProductSpace.mk fun k => (c (T.time a)).map (q k) :=
    (congrArg (symmetricHomeomorph (c (T.time a)).map) hq.symm).trans
      (symmetricMap_mk (c (T.time a)).map q)
  have hn : (markedPoint M (c 0) i j x).1 ∉ T.support := fun h =>
    disjoint_left.1 ((markedMultiData (c 0) Δ).disjoint_closure i)
      (subset_closure (T.support_subset h)) (markedPoint M (c 0) i j x).2.1
  rw [h1, h0]
  refine (T.isTrivialisedFamily.apply_of_notMem a (mem_univ a) _ (h0 ▸ hn)).trans ?_
  exact congrArg SymmetricProductSpace.mk
    (funext fun k => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (q k)))

/-- **Triangles persist.**  Where the classes of triangles of index zero are bounded, the numbers of
triangles of a regular family at the time zero are those of regular families at nearby times, for
all paths near those at the time zero. -/
theorem exists_nhds_triangles (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hp : 2 < p) (hp' : p ≠ ⊤) (hk : M.k = 1) {L : Fin N → Fin N → MarkedPath (c 0)}
    {G₁ : Set (M.Generator i j)} {G₂ : Set (M.Generator j l)} {G₃ : Set (M.Generator i l)}
    (hL₀ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i j))
    (hL₁ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L j l))
    (hL₂ : IsNearlySymmetricPathFor SymmetricProductSpace.mk (markedMultiData (c 0) Δ).nearDiagonal
      (markedMultiData (c 0) Δ).metric (L i l))
    (h₀ : HasPositiveIndexOn (markedMulti M (c 0)) (L i j) (markedPoint M (c 0) i j '' G₁))
    (h₁ : HasPositiveIndexOn (markedMulti M (c 0)) (L j l) (markedPoint M (c 0) j l '' G₂))
    (h₂ : HasPositiveIndexOn (markedMulti M (c 0)) (L i l) (markedPoint M (c 0) i l '' G₃))
    {G₂' : Set (M.Generator j l)}
    (hB : HasBoundedTriangles (markedMultiData (c 0) Δ) (markedPoint M (c 0) i j '' G₁)
      (markedPoint M (c 0) j l '' G₂') (markedPoint M (c 0) i l '' G₃))
    {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : (markedMultiData (c 0) Δ).IsRegularFamily p L i j l K₀)
    (hG₂ : G₂' ⊆ G₂ := by exact subset_rfl) :
    ∃ O₀ ∈ 𝓝 (L i j), ∃ O₁ ∈ 𝓝 (L j l), ∃ O₂ ∈ 𝓝 (L i l), ∀ᶠ a in 𝓝 0,
      ∀ L' : Fin N → Fin N → MarkedPath (c (T.time a)),
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i j) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' j l) →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk
          (markedMultiData (c (T.time a)) Δ).nearDiagonal
          (markedMultiData (c (T.time a)) Δ).metric (L' i l) →
        pullbackPath (T.map a) (L' i j) ∈ O₀ → pullbackPath (T.map a) (L' j l) ∈ O₁ →
        pullbackPath (T.map a) (L' i l) ∈ O₂ →
        ∃ K, (markedMultiData (c (T.time a)) Δ).IsRegularFamily p L' i j l K ∧
          ∀ (m : Fin M.k), ∀ x ∈ G₁, ∀ y ∈ G₂', ∀ v ∈ G₃, ∀ n,
            triangles (D := markedMulti M (c (T.time a))) m K (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) n =
              triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) n := by
  obtain ⟨B, hB⟩ := hB
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m₀ : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  have hw : (markedMulti M (c 0)).w m₀ ∉ ⋃ a, familySet (markedMulti M (c 0)).curve a :=
    (markedMultiData (c 0) Δ).marked_finite_and_off.2 _ ((markedMultiData (c 0) Δ).w_mem m₀)
  obtain ⟨O, hO, O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ :=
    exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily (D := markedMulti M (c 0))
      (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily hσ T.support_subset hij hjl hil hp hp' hk
      hL₀ hL₁ hL₂ hK₀ h₀ h₁ h₂ (M := B) hw (Λ := univ)
      (fun x hx y hy v hv ψ hψ _ h0 => hB x hx y hy v hv ψ hψ h0) (image_mono hG₂)
  refine ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, ?_⟩
  filter_upwards [hO] with a ha L' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂'
  have hcurve : ∀ i, range ∘ (diagramAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily
      (mem_univ a)).curve i = range ∘ (markedMulti M (c (T.time a))).curve i := fun i =>
    funext fun k => congrArg range
      (funext fun s => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.curve i k s)))
  have hV : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).nearDiagonal = (markedMultiData (c (T.time a)) Δ).nearDiagonal :=
    T.image_nearDiagonal a
  have hmarked : (dataAt (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily (mem_univ a)
      T.support_subset).marked = (markedMultiData (c (T.time a)) Δ).marked := by
    show (c 0).map.symm.trans (c (T.time a)).map '' ((c 0).map '' Δ.marked) =
      (c (T.time a)).map '' Δ.marked
    rw [image_image]
    exact image_congr fun x _ => congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply x)
  have h' := h a ha (mem_univ a) (L' i j) (L' j l) (L' i l)
  rw [hV, hmarked, hcurve i, hcurve j, hcurve l] at h'
  set Δ' := markedMultiData (c (T.time a)) Δ
  obtain ⟨K, hK, hKc⟩ := h' hL₀' hL₁' hL₂' hO₀' hO₁' hO₂' (Δ'.IsRegularFamily p L' i j l)
    fun R hR => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := Δ'.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
        hil hL₀' hL₁' hL₂' hp hp' (fun R _ => Δ'.hasTriangleCoefficients hij hjl _ _ _ R)
        (fun R _ => Δ'.hasTriangleFredholm hij hjl hil hL₀' hL₁' hL₂' hp hp' R) R hR
      exact ⟨hex, U, hU, hd, fun K hK => ⟨hUP K hK, R, hR, K.2⟩⟩
  refine ⟨K, hK, fun m x hx y hy v hv n => ?_⟩
  obtain rfl : m = m₀ := Subsingleton.elim _ _
  have h2 := hKc _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy) _ (mem_image_of_mem _ hv) n
    (mem_univ n)
  have hwa : (c 0).map.symm.trans (c (T.time a)).map ((markedMulti M (c 0)).w m₀) =
      (markedMulti M (c (T.time a))).w m₀ :=
    congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m₀))
  rwa [T.map_markedPoint, T.map_markedPoint, T.map_markedPoint, hwa] at h2

end NearbyMulti

end FurtherProofs.FloerNaturality
