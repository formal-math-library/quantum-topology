/-
The parity of the number of triangles from which no disc can split off, for all regular families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.BaseFamily
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.GenericNear
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyTriangles.TriangleCount
import Canon.Lemmas.FloerAnalysis.CONT.JoiningFamily
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant
import Canon.Lemmas.FloerAnalysis.TR.PathFamily
import Canon.Lemmas.FloerAnalysis.TRI.RegularFamilies
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.FixedCorners
import Mathlib.Topology.LocallyConstant.Basic

/-!
# Triangles that do not break: all families

In a class of index zero from whose triangles no disc can split off, the parity of the number of
triangles is the same for all families over the triangle whose triangles in the class are regular,
whatever the paths at the vertices.  For regular families with nearby paths have as many triangles,
and any two triples of paths are joined by a family of them.

## Main results

* `FurtherNotions.UnbrokenTriangles.exists_nhds_regular`: nearby paths.
* `FurtherNotions.UnbrokenTriangles.natCast_ncard_triangleModuli_eq`: all paths.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
  {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
    Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
  (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
    x.1 y.1 v.1 u)

include Δ hij hjl hil hp hp' hJ in
/-- Generic families are regular. -/
theorem holdsForGenericTriangleFamily_regular :
    HoldsForGenericTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
      Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) fun F =>
        ∃ T, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
            Δ.marked Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T F ∧
          HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p F :=
  fun T hT => by
    obtain ⟨hex, G, hG, hd, hGP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij hjl hil
      (hJ 0) (hJ 1) (hJ 2) hp hp' (fun T _ => Δ.hasTriangleCoefficients hij hjl _ _ _ T)
      (fun T _ => Δ.hasTriangleFredholm hij hjl hil (hJ 0) (hJ 1) (hJ 2) hp hp' T) T hT
    exact ⟨hex, G, hG, hd, fun F hF => ⟨T, F.2, hGP F hF⟩⟩

include Δ hij hjl hil hP hk hμ hp hp' hJ hK hreg in
/-- **Nearby paths at the vertices.**  When the triangles of the class are regular they are finitely
many, and for all paths near those at the vertices some regular family has as many of them. -/
theorem exists_nhds_regular : (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Finite ∧
    ∃ O : Fin 3 → Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
      (∀ m, O m ∈ 𝓝 (J m)) ∧ ∀ J' : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
          (SymmetricProductSpace D.Surface D.d),
        (∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J' m)) →
        (∀ m, J' m ∈ O m) → ∃ T' K', IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
            (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T' K' ∧
          HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p K' ∧
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k).ncard =
            (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard := by
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  have hbase := fun m => (isNearlySymmetricThrough_base_iff hF hσ).2 (hJ m)
  have hfam := isTriangleFamilyThrough_base hF hσ (hK.mono (le_max_left T 1))
  have hcount : ∀ {τ : ℕ → ℝ} {L : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d)}
      {F : ℕ → EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
        (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric (max T 1) atTop τ L F 0 J
        K → ∀ᶠ n in atTop, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) k).Finite ∧
          (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (F n) k).ncard =
            (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard := fun {τ L F} h => by
    refine (h.eventually_ncard_eq hF hσ (empty_subset _) hij hjl hil hp hp' (G := {k})
      (by simpa using hμ) (by simpa using hreg) fun φ c u hφ hu => ?_).mono fun n hn => hn k rfl
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hφ.eventually (h.path.and h.family))
    have hn := fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)
    obtain ⟨ψ, hψ, U, hU, ht⟩ := exists_subseq_tendsto Δ hij hjl hil hP hk
      (fun n m => isNearlySymmetricPathFor_of_base hF hσ ((hn n).1 m)) hJ
      (fun n => isTriangleFamily_of_base hF hσ i j l (hn n).2) (hK.mono (le_max_left T 1))
      (h.tendsto_family.comp (hφ.comp (tendsto_add_atTop_nat n₀)))
      (u := fun n => u (n + n₀)) fun n => (hu (n + n₀)).1 ▸ (hu (n + n₀)).2
    exact ⟨fun n => ψ n + n₀, fun _ _ h => Nat.add_lt_add_right (hψ h) n₀, k, rfl, U, hU, ht⟩
  obtain ⟨O₀, hO₀, O, hO, hgen⟩ := exists_nhds_forall_generic hF (empty_subset _) i j l
    (le_max_right T 1) hbase hfam (Z := fun F => (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k).ncard =
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard) fun h => (hcount h).mono fun n hn => hn.2
  have hfin : ∀ᶠ _ : ℕ in atTop, (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).Finite ∧ _ :=
    hcount (τ := fun _ => 0) (L := fun _ => J) {
      base_path := hbase
      base_family := hfam
      path := Eventually.of_forall fun _ => hbase
      family := Eventually.of_forall fun _ => hfam
      tendsto_param := tendsto_const_nhds
      tendsto_path := fun _ => tendsto_const_nhds
      tendsto_family := tendsto_const_nhds }
  refine ⟨hfin.exists.choose_spec.1, O, hO, fun J' hJ' hJO => ?_⟩
  have hV : (dataAt hF (mem_univ 0) (empty_subset _)).nearDiagonal = Δ.nearDiagonal := image_id _
  have hB : (dataAt hF (mem_univ 0) (empty_subset _)).marked = Δ.marked := image_id _
  obtain ⟨K', ⟨T', hK', hreg'⟩, hcard⟩ := hgen 0 (mem_of_mem_nhds hO₀) (mem_univ _) J'
    (fun k => by rw [hV]; exact hJ' k) (fun k => by rw [pullbackPath_refl]; exact hJO k)
    _ (by rw [hV, hB]; exact holdsForGenericTriangleFamily_regular Δ hij hjl hil hp hp' hJ')
  have hpull : pullbackFamily (Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) K' = K' :=
    funext fun z => congrFun (pullbackPath_refl fun _ => K' z) 0
  exact ⟨T', K', hK', hreg', hpull ▸ hcard⟩

include Δ hij hjl hil hP hk hμ hp hp' hJ hK hreg in
/-- **The parity of the number of triangles.**  For any two families over the triangle whose
triangles of the class are regular, the numbers of these triangles are finite and have the same
parity. -/
theorem natCast_ncard_triangleModuli_eq
    {J' : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ' : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J' m))
    {T' : ℝ} {K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T' K')
    (hreg' : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    ((triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard : ZMod 2) =
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k).ncard := by
  choose L hL hL₀ hL₁ hLs using fun m =>
    (Δ.pairData i j hij).toNearlySymmetricData.exists_joiningFamily (hJ m) (hJ' m)
  let S : ℝ → Prop := fun t => ∀ R F, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L 0 t) (L 1 t) (L 2 t) R F →
    HasRegularTriangles (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) p F →
    ((triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard : ZMod 2) =
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k).ncard
  have hnear : ∀ {t R F}, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L 0 t) (L 1 t) (L 2 t) R F →
      (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k, IsRegularTriangle p F
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u) →
      ∀ᶠ s in 𝓝 t, S s ↔ ((triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k).ncard : ZMod 2) =
        (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k).ncard := fun {t R F} hF hregF => by
    obtain ⟨-, O, hO, h⟩ := exists_nhds_regular Δ hij hjl hil hP hk hμ hp hp'
      (J := fun m => L m t) (fun m => hL m t) hF hregF
    filter_upwards [eventually_all.2 fun m => ((continuousOn_smoothFamily isOpen_univ
      (hLs m)).continuousAt univ_mem).eventually (hO m)] with s hs
    obtain ⟨R₁, F₁, hF₁, hreg₁, hcard⟩ := h (fun m => L m s) (fun m => hL m s) hs
    refine ⟨fun hS => hcard ▸ hS R₁ F₁ hF₁ hreg₁, fun heq R₂ F₂ hF₂ hreg₂ => ?_⟩
    have := natCast_card_triangleModuli_eq Δ hij hjl hil hP hk hμ (J := fun m => L m s)
      (fun m => hL m s) hp hp' hF₁ hreg₁ hF₂ hreg₂
    rwa [Nat.card_coe_set_eq, hcard, Nat.card_coe_set_eq, ← heq] at this
  have hloc : IsLocallyConstant S := (IsLocallyConstant.iff_eventually_eq S).2 fun t => by
    obtain ⟨⟨F₀, hF₀⟩, G, -, hd, hG⟩ := holdsForGenericTriangleFamily_regular Δ hij hjl hil hp hp'
      (J := fun m => L m t) (fun m => hL m t) 1 le_rfl
    obtain ⟨F, hF⟩ := hd.nonempty_iff.2 ⟨⟨F₀, hF₀⟩⟩
    obtain ⟨R, hR, hregF⟩ := hG F hF
    have h := hnear hR fun u hu => hregF _ _ _ k u hu
    exact h.mono fun s hs => propext (hs.trans h.self_of_nhds.symm)
  have h₀ : S (-1) := (hnear (by rwa [hL₀ 0 _ le_rfl, hL₀ 1 _ le_rfl, hL₀ 2 _ le_rfl])
    hreg).self_of_nhds.2 rfl
  exact (hnear (by rwa [hL₁ 0 _ le_rfl, hL₁ 1 _ le_rfl, hL₁ 2 _ le_rfl]) hreg').self_of_nhds.1
    ((hloc.apply_eq_of_preconnectedSpace (-1) 1).mp h₀)

end FurtherNotions.UnbrokenTriangles

end
