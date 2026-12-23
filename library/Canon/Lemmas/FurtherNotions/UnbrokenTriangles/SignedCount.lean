/-
The signed number of triangles from which no disc can split off.
-/
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.FollowingFamily
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.NearbySigns
import Canon.Lemmas.FurtherNotions.UnbrokenTriangles.SignedPath

/-!
# The signed number of triangles that do not break

In a class of index zero from whose triangles no disc can split off, the signed number of triangles
is the same for all families over the triangle whose triangles in the class are regular, whatever
the paths at the vertices, when the signs come from one orientation for all tamed families.  For
moving paths the triangles of a regular family continue with their signs.

## Main results

* `FurtherNotions.UnbrokenTriangles.eventually_finsum_eq`: sums over solutions that continue uniquely.
* `FurtherNotions.UnbrokenTriangles.eventually_exists_finsum_triangleSign_eq`: nearby paths.
* `FurtherNotions.UnbrokenTriangles.finsum_triangleSign_eq`: all paths.
-/

open Complex Filter Set Metric HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open HeegaardFloer.PathCoefficients
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FurtherNotions.UnbrokenTriangles

/-- **The sum over solutions that continue uniquely.**  Let finitely many limiting solutions each
continue uniquely nearby, with the same weight, and let sequences of solutions have subsequences
that converge to limiting ones.  Then the sums of the weights are eventually the same. -/
theorem eventually_finsum_eq {P Ω A : Type*} [TopologicalSpace Ω] [T2Space Ω] [AddCommMonoid A]
    {l : Filter P} [l.IsCountablyGenerated] {M : P → Set Ω} {M₀ : Set Ω} (hfin : M₀.Finite)
    {f : P → Ω → A} {f₀ : Ω → A}
    (hcont : ∀ u ∈ M₀, ∃ U ∈ 𝓝 u, ∃ w : P → Ω, Tendsto w l (𝓝 u) ∧ ∀ᶠ p in l, w p ∈ M p ∧
      f p (w p) = f₀ u ∧ ∀ v ∈ U, v ∈ M p → v = w p)
    (hcompact : ∀ (p : ℕ → P) (v : ℕ → Ω), Tendsto p atTop l → (∀ n, v n ∈ M (p n)) →
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ u ∈ M₀, Tendsto (v ∘ φ) atTop (𝓝 u)) :
    ∀ᶠ p in l, ∑ᶠ v ∈ M p, f p v = ∑ᶠ u ∈ M₀, f₀ u := by
  obtain h | h := isEmpty_or_nonempty Ω
  · exact .of_forall fun p => (finsum_of_isEmpty _).trans (finsum_of_isEmpty _).symm
  choose! U hU w hw hev using hcont
  have hinj : ∀ᶠ p in l, ∀ u ∈ M₀, ∀ u' ∈ M₀, u ≠ u' → w u p ≠ w u' p := by
    refine (eventually_all_finite hfin).2 fun u hu =>
      (eventually_all_finite hfin).2 fun u' hu' => ?_
    by_cases h : u = u'
    · exact Eventually.of_forall fun _ hne => absurd h hne
    · exact (((hw u hu).prodMk_nhds (hw u' hu')).eventually
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds h)).mono fun _ h _ => h
  filter_upwards [hinj, (eventually_all_finite hfin).2 hev,
    eventually_forall_of_near (M := M) (M₀ := M₀) (Q := fun p v => ∃ u ∈ M₀, w u p = v)
      (fun u hu => ⟨U u, hU u hu, (hev u hu).mono fun p hp v hv =>
        ⟨u, hu, (hp.2.2 v hv.2 hv.1).symm⟩⟩) hcompact] with p hi he hs
  exact (finsum_mem_eq_of_bijOn (fun u => w u p) ⟨fun u hu => (he u hu).1,
    fun u hu u' hu' h => by_contra fun hne => hi u hu u' hu' hne h, hs⟩
    fun u hu => (he u hu).2.1.symm).symm

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {P : Set D.Surface} (hP : SeesDiscs D i j l P)
  {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {k : D.TriClass x y v}
  (hk : ∀ s ∈ P, IsTriangleMultiplicity s k 0)
  (hμ : IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) k 0)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
  {𝒥ab 𝒥bc 𝒥ac :
    Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
  {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
  {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
  {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  {G : Set (D.Generator i j)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac {K | FarFloer.Signs.IsTamedTriangleFamily
    (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) K} G)

include Δ hij hjl hil hP hk hμ hp hp' in
/-- **Nearby paths at the vertices.**  Let paths at the vertices depend smoothly on a parameter.
For parameters near that of a regular family there is a regular family with the same signed number
of triangles. -/
theorem eventually_exists_finsum_triangleSign_eq
    {L : ℝ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hL : ∀ s m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (L s m))
    (hLs : ∀ m x₀, ContDiffOn ℝ ∞
      (fun a : ℝ × (ℝ × (Fin D.d → ℂ)) => coefficients (L a.1 m) x₀ a.2)
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ (extChartAt 𝓘(ℝ, Fin D.d → ℂ) x₀).target)))
    {t : ℝ} {T : ℝ}
    {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (L t 0) (L t 1) (L t 2) T K)
    (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    ∀ᶠ s in 𝓝 t, ∃ T' K', IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (L s 0) (L s 1) (L s 2) T' K' ∧
      (∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u) ∧
      ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, o.triangleSign K' k u =
        ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, o.triangleSign K k u := by
  obtain ⟨H, O, hO, htO, rfl, hH, hHs⟩ := exists_followingFamily (le_max_right T 1) hL hLs
    (hK.mono (le_max_left T 1))
  have hF : IsTrivialisedFamily (T := fun _ : ℝ => D.Surface)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞)
      (fun _ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      Δ.metric (fun _ => Δ.metric) univ 0 ∅ :=
    (Δ.pairData i j hij).toNearlySymmetricData.isTrivialisedFamily_refl
  have hσ : ∀ x, Diffeomorph.refl 𝓘(ℝ, ℂ) D.Surface ∞ x = Diffeomorph.refl 𝓘(ℂ) D.Surface ∞ x :=
    fun x => rfl
  have hHc := (continuousOn_familyTopology hO hHs).continuousAt (hO.mem_nhds htO)
  have hlim : IsTriangleFamilyLimit (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ)
      (SymmetricProductSpace D.Surface D.d) ∞) Δ.nearDiagonal Δ.metric (max T 1) (𝓝 t)
      (fun _ => 0) L H 0 (L t) (H t) := {
    base_path := fun m => (isNearlySymmetricThrough_base_iff hF hσ).2 (hL t m)
    base_family := isTriangleFamilyThrough_base hF hσ (hH t htO)
    path := .of_forall fun s m => (isNearlySymmetricThrough_base_iff hF hσ).2 (hL s m)
    family := (hO.eventually_mem htO).mono fun s hs => isTriangleFamilyThrough_base hF hσ (hH s hs)
    tendsto_param := tendsto_const_nhds
    tendsto_path := fun m => (continuousOn_smoothFamily isOpen_univ (hLs m)).continuousAt univ_mem
    tendsto_family := hHc }
  have hcompact : ∀ (φ : ℕ → ℝ)
      (w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)),
      Tendsto φ atTop (𝓝 t) → (∀ n, w n ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H (φ n)) k) →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H t) k,
        Tendsto (w ∘ ψ) atTop (𝓝 u) := fun φ w hφ hw => by
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hφ.eventually (hO.eventually_mem htO))
    have hn := fun n => hn₀ (n + n₀) (Nat.le_add_left n₀ n)
    obtain ⟨ψ, hψ, u, hu, ht⟩ := exists_subseq_tendsto Δ hij hjl hil hP hk
      (fun n m => hL (φ (n + n₀)) m) (hL t) (fun n => hH _ (hn n)) (hH t htO)
      (hlim.tendsto_family.comp (hφ.comp (tendsto_add_atTop_nat n₀))) (u := fun n => w (n + n₀))
      fun n => hw (n + n₀)
    exact ⟨fun n => ψ n + n₀, fun _ _ h => Nat.add_lt_add_right (hψ h) n₀, u, hu, ht⟩
  have hcont := fun u (hu : u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H t) k) =>
    hlim.exists_tendsto_unique_triangle hF hσ (empty_subset _) hij hjl hil hp hp' hμ hu (hreg u hu)
  filter_upwards [hO.eventually_mem htO, eventually_forall_of_near
      (M := fun s => triangleModuli 𝓘(ℝ, Fin D.d → ℂ) (H s) k)
      (Q := fun s => IsRegularTriangle p (H s) (torus (range ∘ D.curve i))
        (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l)) x.1 y.1 v.1) (fun u hu => by
          obtain ⟨U, hU, w, -, hev⟩ := hcont u hu
          exact ⟨U, hU, hev.mono fun s hs w' hw' => hs.2.2 w' hw'.2 hw'.1 ▸ hs.2.1⟩) hcompact,
    eventually_finsum_eq (f := fun s u => o.triangleSign (H s) k u)
      (exists_nhds_regular Δ hij hjl hil hP hk hμ hp hp' (hL t) (hH t htO) hreg).1 (fun u hu => by
        obtain ⟨U, hU, w, hw, hev⟩ := hcont u hu
        refine ⟨U, hU, w, hw, ?_⟩
        filter_upwards [hev, eventually_exists_triangleSign_eq Δ hij hjl hil hμ hp hp' hO hL hH hHs
          o htO hu (hreg u hu) hU] with s ⟨h₁, _, h₃⟩ ⟨w', hw'U, hw', hs⟩
        exact ⟨h₁, h₃ w' hw'U hw' ▸ hs, h₃⟩) hcompact] with s hs hr he
  exact ⟨max T 1, H s, hH s hs, hr, he⟩

include Δ hij hjl hil hP hk hμ hp hp' in
/-- **The signed number of triangles.**  For any two families over the triangle whose triangles of
the class are regular, the signs of these triangles, in one orientation for all tamed families, have
the same sum. -/
theorem finsum_triangleSign_eq
    {J : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J m))
    {T : ℝ} {K : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J 0) (J 1) (J 2) T K)
    (hreg : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, IsRegularTriangle p K
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u)
    {J' : Fin 3 → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hJ' : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J' m))
    {T' : ℝ} {K' : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hK' : IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) Δ.marked
      Δ.nearDiagonal Δ.metric (J' 0) (J' 1) (J' 2) T' K')
    (hreg' : ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, IsRegularTriangle p K'
      (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
      x.1 y.1 v.1 u) :
    ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K k, o.triangleSign K k u =
      ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K' k, o.triangleSign K' k u := by
  choose L hL hL₀ hL₁ hLs using fun m =>
    (Δ.pairData i j hij).toNearlySymmetricData.exists_joiningFamily (hJ m) (hJ' m)
  let n : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → ℤ := fun F =>
    ∑ᶠ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k, o.triangleSign F k u
  let IsReg (t : ℝ)
      (F : EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
    (∃ R, IsTriangleFamily (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l)
        Δ.marked Δ.nearDiagonal Δ.metric (L 0 t) (L 1 t) (L 2 t) R F) ∧
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin D.d → ℂ) F k, IsRegularTriangle p F
        (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))
        x.1 y.1 v.1 u
  have hnear : ∀ {t F}, IsReg t F → ∀ᶠ s in 𝓝 t, (∀ F', IsReg s F' → n K = n F') ↔ n K = n F :=
    fun {t F} ⟨⟨R, hF⟩, hregF⟩ => by
      filter_upwards [eventually_exists_finsum_triangleSign_eq Δ hij hjl hil hP hk hμ hp hp' o
        (L := fun s m => L m s) (fun s m => hL m s) hLs hF hregF] with s ⟨R₁, F₁, hF₁, hreg₁, he⟩
      refine ⟨fun h => (h F₁ ⟨⟨R₁, hF₁⟩, hreg₁⟩).trans he, fun h F₂ ⟨⟨R₂, hF₂⟩, hreg₂⟩ =>
        h.trans (he.symm.trans ?_)⟩
      exact finsum_triangleSign_eq_of_path Δ hij hjl hil hP hk hμ hp hp' (J := fun m => L m s)
        (fun m => hL m s) hF₁ hreg₁ o hF₂ hreg₂
  have hloc : IsLocallyConstant fun t => ∀ F, IsReg t F → n K = n F :=
    (IsLocallyConstant.iff_eventually_eq _).2 fun t => by
      obtain ⟨⟨F₀, hF₀⟩, G, -, hd, hG⟩ := holdsForGenericTriangleFamily_regular Δ hij hjl hil hp hp'
        (J := fun m => L m t) (fun m => hL m t) 1 le_rfl
      obtain ⟨F, hF⟩ := hd.nonempty_iff.2 ⟨⟨F₀, hF₀⟩⟩
      obtain ⟨R, hR, hregF⟩ := hG F hF
      have h := hnear (t := t) ⟨⟨R, hR⟩, fun u hu => hregF _ _ _ k u hu⟩
      exact h.mono fun s hs => propext (hs.trans h.self_of_nhds.symm)
  have h₀ := (hnear (t := -1) ⟨⟨T, by rwa [hL₀ 0 _ le_rfl, hL₀ 1 _ le_rfl, hL₀ 2 _ le_rfl]⟩,
    hreg⟩).self_of_nhds.2 rfl
  exact (hnear (t := 1) ⟨⟨T', by rwa [hL₁ 0 _ le_rfl, hL₁ 1 _ le_rfl, hL₁ 2 _ le_rfl]⟩,
    hreg'⟩).self_of_nhds.1 ((hloc.apply_eq_of_preconnectedSpace (-1) 1).mp h₀)

end FurtherNotions.UnbrokenTriangles

end
