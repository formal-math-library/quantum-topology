/-
Triangles that avoid the basepoint on nearby surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.NearbyTriangles
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedPaths

/-!
# Triangles that avoid the basepoint on nearby marked surfaces

On an admissible multi-diagram let a regular family over the triangle have regular paths at its
vertices.  For all paths near these on nearby marked surfaces there are regular families with as
many triangles that avoid the basepoint.

## Main results

* `FurtherProofs.ContactClass.exists_bound_triangle`: one bound for all corners.
* `FurtherProofs.ContactClass.exists_nhds_hatTriangles`: nearby marked surfaces.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
  FurtherTheory.FloerNaturality FurtherProofs.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {i j l : Fin N}

/-- On an admissible multi-diagram with one basepoint the classes of triangles that avoid it and are
nowhere negative have bounded multiplicities, with one bound for all corners. -/
theorem exists_bound_triangle {D : MultiDiagram N} (Δ : MultiAnalyticData D) (hk : D.k = 1)
    (hD : D.IsAdmissible) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (m : Fin D.k) :
    ∃ B : ℕ, ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v), IsTriangleMultiplicity (D.w m) ψ 0 →
      (∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → 0 ≤ k) →
      ∀ z ∈ Δ.marked, ∀ k, IsTriangleMultiplicity z ψ k → k ≤ (B : ℤ) := by
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    infer_instance
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  choose B hB using fun q : D.Generator i j × D.Generator j l × D.Generator i l =>
    Δ.exists_multiplicity_bound_triangle hD hij hjl hil q.1 q.2.1 q.2.2
  obtain ⟨B', hB'⟩ := Finite.exists_le B
  exact ⟨B', fun x y v ψ h0 hψ z hz k hk => (hB (x, y, v) ψ
    (D.isWFreeTriangle_of_zero fun m' => Subsingleton.elim m m' ▸ h0) hψ z hz k hk).trans
      (by exact_mod_cast hB' (x, y, v))⟩

variable {M : MultiDiagram N} {Δ : MultiAnalyticData M} {c : ℝ → MarkedSurface M.Surface}

/-- **Triangles that avoid the basepoint persist** for all paths near those at the vertices of a
regular family. -/
theorem exists_nhds_hatTriangles [Fact (1 ≤ (3 : ℝ≥0∞))] (T : NearbyMulti Δ c) (hij : i ≠ j)
    (hjl : j ≠ l) (hil : i ≠ l) (hk : M.k = 1) (hM : (markedMulti M (c 0)).IsAdmissible)
    {P₀ Q₀ R₀ : MarkedPath (c 0)} (hP₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 i j hij P₀)
    (hQ₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 j l hjl Q₀)
    (hR₀ : (markedMultiData (c 0) Δ).IsRegularPath 3 i l hil R₀)
    {K₀ : (markedMulti M (c 0)).FamilyOn}
    (hK₀ : IsFamilyOver (markedMultiData (c 0) Δ) i j l P₀ Q₀ R₀ K₀) :
    ∃ O₀ ∈ 𝓝 P₀, ∃ O₁ ∈ 𝓝 Q₀, ∃ O₂ ∈ 𝓝 R₀, ∀ᶠ a in 𝓝 0,
      ∀ P Q R : MarkedPath (c (T.time a)),
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i j hij P →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 j l hjl Q →
        (markedMultiData (c (T.time a)) Δ).IsRegularPath 3 i l hil R →
        pullbackPath (T.map a) P ∈ O₀ → pullbackPath (T.map a) Q ∈ O₁ →
        pullbackPath (T.map a) R ∈ O₂ →
        ∃ K, IsFamilyOver (markedMultiData (c (T.time a)) Δ) i j l P Q R K ∧
          ∀ (m : Fin M.k) (x : M.Generator i j) (y : M.Generator j l) (v : M.Generator i l),
            triangles (D := markedMulti M (c (T.time a))) m K (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) 0 =
              triangles (D := markedMulti M (c 0)) m K₀ (markedPoint M _ i j x)
                (markedPoint M _ j l y) (markedPoint M _ i l v) 0 := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨σ, hσ⟩ := T.exists_holomorphic
  have hsub : Subsingleton (Fin M.k) := by
    rw [hk]
    infer_instance
  let m₀ : Fin M.k := ⟨0, hk ▸ zero_lt_one⟩
  have hw : (markedMulti M (c 0)).w m₀ ∉ ⋃ a, familySet (markedMulti M (c 0)).curve a :=
    (markedMultiData (c 0) Δ).marked_finite_and_off.2 _ ((markedMultiData (c 0) Δ).w_mem m₀)
  obtain ⟨B, hB⟩ := exists_bound_triangle (markedMultiData (c 0) Δ) hk hM hij hjl hil m₀
  have hpos : ∀ {a b : Fin N} {hab : a ≠ b} {P : MarkedPath (c 0)},
      (markedMultiData (c 0) Δ).IsRegularPath 3 a b hab P →
        HasPositiveIndexOn (markedMulti M (c 0)) P univ := fun {a b hab P} hP =>
    hasPositiveIndexOn_of_isLowRegular (Δ := markedMultiData (c 0) Δ) (p := 3) hp hp' hab hP.path
      (fun _ _ _ => iff_of_true trivial trivial) (isLowRegular_of_isRegularPath hP univ)
  obtain ⟨L, rfl, rfl, rfl⟩ := exists_paths_eq (D := markedMulti M (c 0)) hij hjl P₀ Q₀ R₀
  obtain ⟨O, hO, O₀, hO₀, O₁, hO₁, O₂, hO₂, h⟩ :=
    exists_nhds_forall_triangleLevelCount_eq_of_isRegularFamily (D := markedMulti M (c 0))
      (Δ := markedMultiData (c 0) Δ) T.isTrivialisedFamily hσ T.support_subset hij hjl hil hp hp' hk
      hP₀.path hQ₀.path hR₀.path hK₀ (hpos hP₀) (hpos hQ₀) (hpos hR₀) (M := B) hw (Λ := {0})
      (B' := univ) fun x _ y _ v _ ψ _ ⟨n, hn, hψ⟩ h0 => hB x y v ψ (mem_singleton_iff.1 hn ▸ hψ) h0
  refine ⟨O₀, hO₀, O₁, hO₁, O₂, hO₂, ?_⟩
  filter_upwards [hO] with a ha P Q R hP hQ hR hPO hQO hRO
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
  have h' := h a ha (mem_univ a) P Q R
  rw [hV, hmarked, hcurve i, hcurve j, hcurve l] at h'
  set Δ' := markedMultiData (c (T.time a)) Δ
  obtain ⟨K, hK, hKc⟩ := h' hP.path hQ.path hR.path hPO hQO hRO
    (fun K => IsFamilyOver (D := markedMulti M (c (T.time a))) Δ' i j l P Q R K) fun R' hR' => by
      obtain ⟨hex, U, hU, hd, hUP⟩ := Δ'.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl
        hil hP.path hQ.path hR.path hp hp' (fun R _ => Δ'.hasTriangleCoefficients hij hjl _ _ _ R)
        (fun T _ => Δ'.hasTriangleFredholm hij hjl hil hP.path hQ.path hR.path hp hp' T) R' hR'
      exact ⟨hex, U, hU, hd, fun K hK => ⟨hUP K hK, R', hR', K.2⟩⟩
  refine ⟨K, hK, fun m x y v => ?_⟩
  obtain rfl : m = m₀ := Subsingleton.elim _ _
  have h2 := hKc (markedPoint M _ i j x) (mem_univ _) (markedPoint M _ j l y) (mem_univ _)
    (markedPoint M _ i l v) (mem_univ _) 0 (mem_singleton 0)
  have hwa : (c 0).map.symm.trans (c (T.time a)).map ((markedMulti M (c 0)).w m₀) =
      (markedMulti M (c (T.time a))).w m₀ :=
    congrArg (c (T.time a)).map ((c 0).map.symm_apply_apply (M.w m₀))
  rwa [T.map_markedPoint, T.map_markedPoint, T.map_markedPoint, hwa] at h2

end FurtherProofs.ContactClass

end
