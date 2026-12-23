/-
Lemmas only: what holds along sequences of families that tend to the complex structure holds near it.
-/
import Canon.Lemmas.FloerApplications.Based.TRI.Proofs.TriangleLimitAtComplexStructure
import Canon.Lemmas.FloerAnalysis.TR.PathSpace.Taming
import Canon.Lemmas.FloerAnalysis.TRI.FamilyCountable

/-!
# Families near the complex structure

The nearly symmetric paths of data and the smooth families over the triangle form first countable
spaces.  So a property that holds eventually along any sequence of families that tends, with its
paths, to the complex structure holds on a neighbourhood of it.

## Main results

* `FloerTheory.BorderedUniqueness.exists_nhds_of_forall_seq`: the neighbourhoods.
-/

open Set Filter Topology HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.BorderedUniqueness

/-- **Sequences decide.** -/
theorem exists_nhds_of_forall_seq {n : ℕ} {D : FarFloer.Based.MultiDiagram n}
    (Δ : FarFloer.Based.MultiAnalyticData D) (i j l : Fin n) (T : ℝ) {P : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop}
    (h : ∀ J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d),
      (∀ m k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m k)) →
      (∀ k, Tendsto (fun m => J m k) atTop
        (𝓝 (complexStructurePath (SymmetricProductSpace D.Surface D.d)))) →
      ∀ L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d),
        (∀ m, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (J m 0) (J m 1) (J m 2) T (L m)) →
        Tendsto L atTop (𝓝 fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)) →
        ∀ᶠ m in atTop, P (L m)) :
    ∃ O ∈ nhds (X := EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (fun _ => complexStructure (SymmetricProductSpace D.Surface D.d)),
      ∃ N ∈ nhds (X := EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))
        (complexStructurePath (SymmetricProductSpace D.Surface D.d)),
      ∀ J ∈ N, ∀ J' ∈ N, ∀ J'' ∈ N,
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J' →
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J'' →
        ∀ K ∈ O, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric J J' J'' T K → P K := by
  have : CompactSpace D.Surface := D.isOfType.compactSpace
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨A, hA⟩ := Δ.exists_isNearlySymmetric
  set i₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    complexStructurePath (SymmetricProductSpace D.Surface D.d) with hi₀
  set c₀ : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) :=
    fun _ => complexStructure (SymmetricProductSpace D.Surface D.d) with hc₀
  have hi : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric i₀ :=
    Δ.isNearlySymmetricPathFor_complexStructurePath
  -- the paths
  have hpath : (𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K}]
        i₀).IsCountablyGenerated := by
    have := firstCountableTopology_isNearlySymmetricPathFor (S := D.Surface) (d := D.d)
      (V := Δ.nearDiagonal) (g := Δ.metric)
    rw [nhdsWithin_eq_map_subtype_coe (s := {K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) |
      IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K}) hi]
    infer_instance
  -- the families
  set S : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) :=
    FamilySpace.smoothFamilies (Fin D.d → ℂ) (fun _ _ => univ) with hS
  have hmem : ∀ {Ja Jb Jc : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)} {t : ℝ}
      {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric Ja Jb Jc t K → K ∈ S := fun hK =>
    ⟨((isTriangleFamily_iff (hA i j).1 (hA j l).1).1 hK).1.1, fun _ _ _ => mem_univ _⟩
  have hc : c₀ ∈ S := hmem (Δ.isTriangleFamily_complexStructure i j l)
  have hfam : (𝓝[S] c₀).IsCountablyGenerated := by
    have := FamilySpace.firstCountableTopology_smoothFamilies (E := Fin D.d → ℂ)
      (X := SymmetricProductSpace D.Surface D.d) (A := fun _ _ => univ)
    rw [nhdsWithin_eq_map_subtype_coe (s := S) hc]
    exact Filter.map.isCountablyGenerated (𝓝 (⟨c₀, hc⟩ : S)) _
  obtain ⟨U, hU⟩ := (𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
    (SymmetricProductSpace D.Surface D.d) |
    IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric K}]
      i₀).exists_antitone_basis
  obtain ⟨V, hV⟩ := (𝓝[S] c₀).exists_antitone_basis
  by_contra hno
  push Not at hno
  have hbad : ∀ m, ∃ (J J' J'' : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d))
      (K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (J ∈ U m ∧ J' ∈ U m ∧ J'' ∈ U m ∧ K ∈ V m) ∧
      (IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J' ∧
        IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric J'') ∧
      IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric J J' J'' T K ∧ ¬ P K := by
    intro m
    obtain ⟨O, hO, hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hV.mem m)
    obtain ⟨N, hN, hsubN⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hU.mem m)
    obtain ⟨J, hJ, J', hJ', J'', hJ'', h1, h', h2, K, hK, hfK, hPK⟩ := hno O hO N hN
    exact ⟨J, J', J'', K, ⟨hsubN ⟨hJ, h1⟩, hsubN ⟨hJ', h'⟩, hsubN ⟨hJ'', h2⟩,
      hsub ⟨hK, hmem hfK⟩⟩, ⟨h1, h', h2⟩, hfK,
      hPK⟩
  choose J J' J'' K hnear hpaths hfK hPK using hbad
  have hlimU : ∀ {F : ℕ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d)}, (∀ m, F m ∈ U m) → Tendsto F atTop (𝓝 i₀) :=
    fun hF => (hU.tendsto hF).mono_right nhdsWithin_le_nhds
  obtain ⟨m, hm⟩ := (h (fun m => ![J m, J' m, J'' m])
    (fun m => Fin.forall_fin_succ.2 ⟨(hpaths m).1,
      Fin.forall_fin_two.2 (hpaths m).2⟩)
    (Fin.forall_fin_succ.2 ⟨hlimU fun m => (hnear m).1,
      Fin.forall_fin_two.2 ⟨hlimU fun m => (hnear m).2.1, hlimU fun m => (hnear m).2.2.1⟩⟩) K hfK
    ((hV.tendsto fun m => (hnear m).2.2.2).mono_right nhdsWithin_le_nhds)).exists
  exact hPK m hm

end FloerTheory.BorderedUniqueness
