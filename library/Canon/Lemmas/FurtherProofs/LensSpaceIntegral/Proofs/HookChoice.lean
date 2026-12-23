/-
Lemmas only: paths and a family beside a path of the knot's diagram with one triangle each.
-/
import Canon.Lemmas.FloerApplications.Signs.Counts.Proofs.TriangleUnit
import Canon.Lemmas.FloerApplications.Signs.Marked.Proofs.SignedTriangles
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingDiagDirections
import Canon.Lemmas.FloerAnalysis.SURG.TriangleParity
import Canon.Lemmas.FloerAnalysis.SURG.WindingData
import Canon.Lemmas.FloerAnalysis.SURG.WindingThetaGrading
import Canon.Lemmas.FurtherProofs.LensSpaceIntegral.Proofs.CutPotential

/-!
# One triangle beside every generator of a winding diagram

The product of the triangles beside a generator is regular and is the only holomorphic triangle in
the classes that vanish at the test points.  So near the complex structure these classes have one
triangle of index zero.  Beside a good path of the knot's diagram near the complex structure there
are good paths of the other two pairs of a winding triple with any generic properties and one
regular family over the triangle, for both basepoints at once, for which this holds.

## Main results

* `FurtherProofs.LensSpaceIntegral.exists_hook_choice`: the paths and the family.
-/

open Set Filter Topology Metric Function HeegaardFloer HeegaardFloer.ClassMaslov Manifold3
open FloerAnalysis FloerAnalysis.Surgery FarFloer FarFloer.Signs
open scoped Manifold ContDiff Topology Real ENNReal

noncomputable section

namespace FurtherProofs.LensSpaceIntegral

section Count

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} (F : WindingFrame S d) {a b : ℕ} {σ : Fin d → Circle} {k : ℕ} {t : ℝ}
  {ht : |t| ≤ 1 / 4} {h0 : t ≠ 0} {Hb H : Fin d → ℝ → ℝ}

/-- **One triangle beside a generator.**  Along families that tend to the complex structure the
classes that vanish at the test points eventually have exactly one triangle of index zero. -/
private theorem eventually_ncard_diag (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ)
    (hk : k ≤ a + b)
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hb : (t = -(1 / 4) ∧ a ≤ k) ∨ (t = 1 / 4 ∧ k ≤ a))
    (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    {x : (F.tripleAt a b ht h0).Generator 0 1} {y : (F.tripleAt a b ht h0).Generator 1 2}
    {v : (F.tripleAt a b ht h0).Generator 0 2}
    (hx : x.1 = SymmetricProductSpace.mk fun j =>
      F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j))
    (hy : y.1 = F.theta a b) (hv : v.1 = SymmetricProductSpace.mk fun j => F.core j (σ j))
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d))
    (hL : ∀ n, IsTriangleFamily (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure _)) :
    ∀ᶠ n in atTop, (trianglesVanishingAt (F.tripleAt a b ht h0) 0 1 2 (L n) x.1 y.1 v.1
      (F.diagTestPoints a b σ k ht h0)).ncard = 1 := by
  set D₀ := F.diagTestPoints a b σ k ht h0
  have hbd := F.exists_bound_diag hσ hk hW (hb.imp And.left And.left) hadm Δ hx hy hv
  have hpos₁ := F.hasPositiveDiscsAt_diag_left (ht := ht) (h0 := h0) hσ hk hx
  have hpos₂ := F.hasPositiveDiscsAt_diag_theta (ht := ht) (h0 := h0) hσ hk hy
  have hpos₃ := F.hasPositiveDiscsAt_diag_right (ht := ht) (h0 := h0) hσ hk hv
  obtain ⟨u₀, huniq⟩ := F.exists_diag_singleton hσ hk hb hx hy hv
  obtain ⟨ψ, hψ, hu₀⟩ := huniq.symm.subset rfl
  obtain ⟨h₀, -, hsm, hhol⟩ := id hu₀
  choose Ψ hΨ using F.exists_isDiagTriangle hσ hk (a := a) (b := b)
  have hoff : ∀ q ∈ D₀, ∀ m, q ∉ range (F.lower m) ∧ q ∉ range (F.winding a b m) ∧
      q ∉ range (F.core m) := fun q hq m => by
    obtain ⟨h1, h2, h3⟩ := F.notMem_curves_iff.1 (F.diagTestPoints_off hq)
    exact ⟨fun h => h1 (mem_iUnion.2 ⟨m, h⟩), fun h => h2 (mem_iUnion.2 ⟨m, h⟩),
      fun h => h3 (mem_iUnion.2 ⟨m, h⟩)⟩
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨v, hv'⟩ := v
  subst hx hy hv
  have hu : ∀ z, u₀ z = SymmetricProductSpace.mk fun j => F.band j (Ψ j z) :=
    F.eq_mk_of_zero_diagTestPoints (ht := ht) (h0 := h0) hσ hk hΨ hψ hu₀
  obtain ⟨e, he⟩ := id hσ
  have hlevel : ∀ j, F.diagLevel σ k j ∈ F.level j (e j) := fun j =>
    ((F.isRadial j).mem_iff (e j) (F.diagLevel σ k j, 0) (by simp)).1
      (F.band_diagLevel_zero j ▸ he j)
  choose h O χ w σa σb σc La Lb Lc mx my hχ hwc hwO hhw hLac hLcc hLbc ha hc hb' hmx hmy hmv using
    fun j => F.exists_diagDirections hσ hk (hΨ j) (hlevel j)
  have hcirc : ∀ s : ℝ, Complex.exp (s * Complex.I) ∈ closedBall (0 : ℂ) 1 := fun s =>
    mem_closedBall_zero_iff.2 (Complex.norm_exp_ofReal_mul_I s).le
  have himg : ∀ j, (h j ∘ w j) '' closedBall 0 1 ⊆ F.band j '' bandStrip := fun j =>
    image_subset_iff.2 fun z hz =>
      ⟨Ψ j z, (hΨ j).subset_strip ((hΨ j).bijOn.mapsTo hz), (hhw j z hz).symm⟩
  refine Signs.eventually_ncard_immersedTriangle Δ (by decide) (by decide) (by decide) hp hp'
    hfred hindex h₀ subset_union_left hoff huniq hJ hlim hL hLlim hχ hwc hwO (fun j j' hjj => ?_)
    (fun z => (hu z).trans (congrArg _ (funext fun j => (hhw j z z.2).symm)))
    hpos₁ hpos₂ hpos₃ hbd e 1 1 (σa := fun s j => σa j s) (σb := fun s j => σb j s)
    (σc := fun s j => σc j s) (La := fun s j => La j s) (Lb := fun s j => Lb j s)
    (Lc := fun s j => Lc j s)
    (fun s hs j => (ha j s hs).1.trans (hhw j _ (hcirc s)).symm)
    (fun s hs j => (hc j s hs).1.trans (hhw j _ (hcirc s)).symm)
    (fun s hs j => (hb' j s hs).1.trans (hhw j _ (hcirc s)).symm) hLac hLcc hLbc
    (fun s hs j => (ha j s hs).2) (fun s hs j => (hc j s hs).2) (fun s hs j => (hb' j s hs).2)
    hmx hmy hmv fun _ => rfl
  refine disjoint_left.2 fun q hq hq' => ?_
  obtain ⟨r, hr, rfl⟩ := himg j hq
  obtain ⟨r', hr', he'⟩ := himg j' hq'
  exact hjj (F.band_disjoint j' j r' r (Isotopy.mem_bandStrip.1 hr') (Isotopy.mem_bandStrip.1 hr)
    he').symm

/-- **One triangle beside every generator at once**, for the basepoint below the meridian with at
least `a` turns and for the one above it with at most `a`. -/
private theorem eventually_forall_ncard_diag
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hadm : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleAt a b ht h0)) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p)
    (hp' : p ≠ ⊤)
    (hfred : HasTriangleFredholm (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (hindex : HasTriangleFredholmIndex (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (complexStructurePath _) (complexStructurePath _)
        (complexStructurePath _) 1 p)
    (J : ℕ → Fin 3 → EndomorphismPath 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d))
    (hJ : ∀ n k, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (J n k))
    (hlim : ∀ k, Tendsto (fun n => J n k) atTop (𝓝 (complexStructurePath _)))
    (L : ℕ → EndomorphismFamily 𝓘(ℝ, Fin (F.tripleAt a b ht h0).d → ℂ)
      (SymmetricProductSpace (F.tripleAt a b ht h0).Surface (F.tripleAt a b ht h0).d))
    (hL : ∀ n, IsTriangleFamily (range ∘ (F.tripleAt a b ht h0).curve 0)
      (range ∘ (F.tripleAt a b ht h0).curve 1) (range ∘ (F.tripleAt a b ht h0).curve 2)
      Δ.marked Δ.nearDiagonal Δ.metric (J n 0) (J n 1) (J n 2) 1 (L n))
    (hLlim : Tendsto L atTop (𝓝 fun _ => complexStructure _)) :
    ∀ᶠ n in atTop, ∀ (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((t = -(1 / 4) ∧ a ≤ k) ∨ (t = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b ht h0).Generator 0 1) (y : (F.tripleAt a b ht h0).Generator 1 2)
        (v : (F.tripleAt a b ht h0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j =>
          F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b ht h0) 0 1 2 (L n) x.1 y.1 v.1
          (F.diagTestPoints a b σ k ht h0)).ncard = 1 := by
  have : Finite {σ : Fin d → Circle // IsCrossingTuple (range ∘ F.lower) F.core σ} :=
    ((Set.Finite.pi (finite_core_lower F)).subset
      fun σ (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) j _ =>
        ⟨hσ.choose j, hσ.choose_spec j⟩).to_subtype
  have := ((F.tripleAt a b ht h0).pair 0 1 (by decide)).finite_generator
  have := ((F.tripleAt a b ht h0).pair 1 2 (by decide)).finite_generator
  have := ((F.tripleAt a b ht h0).pair 0 2 (by decide)).finite_generator
  have h : ∀ᶠ n in atTop, ∀ (s : {σ : Fin d → Circle // IsCrossingTuple (range ∘ F.lower) F.core σ})
      (k : Fin (a + b + 1)) (x : ((F.tripleAt a b ht h0).pair 0 1 (by decide)).Generator)
      (y : ((F.tripleAt a b ht h0).pair 1 2 (by decide)).Generator)
      (v : ((F.tripleAt a b ht h0).pair 0 2 (by decide)).Generator),
      ((t = -(1 / 4) ∧ a ≤ (k : ℕ)) ∨ (t = 1 / 4 ∧ (k : ℕ) ≤ a)) →
      x.1 = SymmetricProductSpace.mk (fun j =>
        F.winding a b j (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ s.1 k j)) →
      y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (s.1 j)) →
      (trianglesVanishingAt (F.tripleAt a b ht h0) 0 1 2 (L n) x.1 y.1 v.1
        (F.diagTestPoints a b s.1 k ht h0)).ncard = 1 := by
    refine eventually_all.2 fun s => eventually_all.2 fun k => eventually_all.2 fun x =>
      eventually_all.2 fun y => eventually_all.2 fun v => ?_
    simp only [eventually_imp_distrib_left]
    exact fun hb hx hy hv => eventually_ncard_diag F s.2 (Nat.lt_succ_iff.1 k.2) hW hb hadm Δ hp
      hp' hfred hindex hx hy hv J hJ hlim L hL hLlim
  exact h.mono fun n hn σ k hσ hk hb x y v hx hy hv =>
    hn ⟨σ, hσ⟩ ⟨k, Nat.lt_succ_iff.2 hk⟩ x y v hb hx hy hv

end Count

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {F : WindingFrame S d} {a b : ℕ} {Hb H : Fin d → ℝ → ℝ}

/-- **One choice for both basepoints.**  For properties generic for the surgered pair and for the
pair of the winding family and the cores and a neighbourhood of the complex structure for the path
of the latter, every good path of the knot's diagram near the complex
structure has beside it good paths with these properties and a regular family, for either
basepoint, at which the classes that vanish at the test points beside a generator have one
triangle. -/
theorem exists_hook_choice [Fact ((1 : ℝ≥0∞) ≤ 4)]
    (hW : IsWindingData (F.band F.μ) F.lower F.core F.longFamily (F.level F.μ) F.μ F.s₀
      (fun _ => id) F.map Hb H)
    (hadmW : ((F.tripleW a b).pair 0 1 (by decide)).IsAdmissible)
    (hadmZ : ((F.tripleZ a b).pair 0 1 (by decide)).IsAdmissible)
    (Δ : MultiAnalyticData (F.tripleW a b)) (hz : F.zPoint ∈ Δ.marked)
    {P₁ P₁₂ : (F.tripleW a b).PathOn → Prop}
    (hP₁ : (Δ.pairData 0 1 (by decide)).HoldsForGenericPath P₁)
    (hP₁₂ : (Δ.pairData 1 2 (by decide)).HoldsForGenericPath P₁₂)
    {O₁₂ : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
    (hO₁₂ : O₁₂ ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d))) :
    ∃ O : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)),
      O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)) ∧
      ∀ J₂ ∈ O, Δ.IsGoodPath 4 0 2 (by decide) J₂ →
        (F.zData Δ hz).IsGoodPath 4 0 2 (by decide) J₂ →
        ∃ J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn, J 0 2 = J₂ ∧ P₁ (J 0 1) ∧ P₁₂ (J 1 2) ∧
          J 1 2 ∈ O₁₂ ∧
          (∀ i j (h : i < j), Δ.IsGoodPath 4 i j h.ne (J i j) ∧
            (F.zData Δ hz).IsGoodPath 4 i j h.ne (J i j)) ∧
          ∃ L, Δ.IsRegularFamily 4 J 0 1 2 L ∧ (F.zData Δ hz).IsRegularFamily 4 J 0 1 2 L ∧
            ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
              IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
              ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
              ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1)
                (y : (F.tripleAt a b hr hr0).Generator 1 2)
                (v : (F.tripleAt a b hr hr0).Generator 0 2),
                x.1 = SymmetricProductSpace.mk (fun j => F.winding a b j
                  (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
                y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
                (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 L x.1 y.1 v.1
                  (F.diagTestPoints a b σ k hr hr0)).ncard = 1 := by
  have hp : (2 : ℝ≥0∞) < 4 := by norm_num
  have hp' : (4 : ℝ≥0∞) ≠ ⊤ := by norm_num
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨_, hd⟩ := Δ.exists_isNearlySymmetric
  -- one triangle beside each generator for families near the constant one
  have hcount := fun {r : ℝ} (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0)
      (Δ' : MultiAnalyticData (F.tripleAt a b hr hr0)) =>
    eventually_forall_ncard_diag F hW hadmZ Δ' hp hp'
      (Δ'.hasTriangleFredholm h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
      (Δ'.hasTriangleFredholmIndex h01 h12 h02
        (Δ'.pairData 0 1 h01).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 1 2 h12).toNearlySymmetricData.isPath_complexStructurePath
        (Δ'.pairData 0 2 h02).toNearlySymmetricData.isPath_complexStructurePath hp hp' 1)
  obtain ⟨O, hO, hfamily⟩ := exists_nhds_forall_generic (hd 0 1).1 (hd 1 2).1
    (Q := fun L => ∀ (r : ℝ) (hr : |r| ≤ 1 / 4) (hr0 : r ≠ 0) (σ : Fin d → Circle) (k : ℕ),
      IsCrossingTuple (range ∘ F.lower) F.core σ → k ≤ a + b →
      ((r = -(1 / 4) ∧ a ≤ k) ∨ (r = 1 / 4 ∧ k ≤ a)) →
      ∀ (x : (F.tripleAt a b hr hr0).Generator 0 1) (y : (F.tripleAt a b hr hr0).Generator 1 2)
        (v : (F.tripleAt a b hr hr0).Generator 0 2),
        x.1 = SymmetricProductSpace.mk (fun j => F.winding a b j
          (windingTuple (fun _ => id) F.μ (1 / 2) (1 / 4) a b F.s₀ σ k j)) →
        y.1 = F.theta a b → v.1 = SymmetricProductSpace.mk (fun j => F.core j (σ j)) →
        (trianglesVanishingAt (F.tripleAt a b hr hr0) 0 1 2 L x.1 y.1 v.1
          (F.diagTestPoints a b σ k hr hr0)).ncard = 1)
    fun J hJ hlim L hL hLlim => by
      filter_upwards [hcount (r := -(1 / 4)) (by norm_num) (by norm_num) Δ J hJ hlim L hL hLlim,
        hcount (r := 1 / 4) (by norm_num) (by norm_num) (F.zData Δ hz) J hJ hlim L hL hLlim]
        with n hw hz' r hr hr0 σ k hσ hk hb x y v hx hy hv
      rcases hb with ⟨rfl, hka⟩ | ⟨rfl, hka⟩
      · exact hw σ k hσ hk (Or.inl ⟨rfl, hka⟩) x y v hx hy hv
      · exact hz' σ k hσ hk (Or.inr ⟨rfl, hka⟩) x y v hx hy hv
  refine ⟨O, hO, fun J₂ hJ₂O hgW hgZ => ?_⟩
  -- the two other paths
  have hchoose : ∀ (i j : Fin 3) (h : i ≠ j), ((F.tripleW a b).pair i j h).IsAdmissible →
      ((F.tripleZ a b).pair i j h).IsAdmissible → ∀ {P : (F.tripleW a b).PathOn → Prop},
      (Δ.pairData i j h).HoldsForGenericPath P →
      ∃ Q : (F.tripleW a b).PathOn, Q ∈ O ∩ O₁₂ ∧ (Δ.pairData i j h).IsPath Q ∧ P Q ∧
        Δ.IsGoodPath 4 i j h Q ∧ (F.zData Δ hz).IsGoodPath 4 i j h Q := by
    intro i j h hw hz' P hP
    obtain ⟨Q, hQO, hQ, hQP⟩ := (Δ.pairData i j h).exists_generic_near_complexStructure
      ((Δ.pairData i j h).holdsForGenericPath_forall (ι := Fin 3)
        (P := ![P, Δ.IsGoodPath 4 i j h, (F.zData Δ hz).IsGoodPath 4 i j h]) (by
          intro c
          fin_cases c
          exacts [hP, Δ.holdsForGenericPath_isGoodPath hp hp' h hw,
            (F.zData Δ hz).holdsForGenericPath_isGoodPath hp hp' h hz'])) (inter_mem hO hO₁₂)
    exact ⟨Q, hQO, hQ, hQP 0, hQP 1, hQP 2⟩
  obtain ⟨J₁, hJ₁O, hJ₁, hJ₁P, g₁W, g₁Z⟩ := hchoose 0 1 h01 hadmW hadmZ hP₁
  obtain ⟨J₁₂, hJ₁₂O, hJ₁₂, hJ₁₂P, g₁₂W, g₁₂Z⟩ := hchoose 1 2 h12
    (F.isAdmissible_thetaDiagram a b (t := -(1 / 4)) (by norm_num) (by norm_num))
    (F.isAdmissible_thetaDiagram a b (t := 1 / 4) (by norm_num) (by norm_num)) hP₁₂
  let J : Fin 3 → Fin 3 → (F.tripleW a b).PathOn :=
    fun i j => if i = 0 then (if j = 1 then J₁ else J₂) else J₁₂
  obtain ⟨L, ⟨hregW, hregZ⟩, hone⟩ := hfamily J₁ hJ₁O.1 J₁₂ hJ₁₂O.1 J₂ hJ₂O hJ₁ hJ₁₂ hgW.path
    (fun L => Δ.IsRegularFamily 4 J 0 1 2 L ∧ (F.zData Δ hz).IsRegularFamily 4 J 0 1 2 L)
    fun T hT => by
      obtain ⟨hex, G, hG, hGd, h⟩ := holdsForGenericTriangleFamily_isRegularFamily Δ h01 h12 h02
        (J := J) hJ₁ hJ₁₂ hgW.path T hT
      exact ⟨hex, G, hG, hGd, fun L hL => ⟨h L hL, h L hL⟩⟩
  refine ⟨J, rfl, hJ₁P, hJ₁₂P, hJ₁₂O.2, fun i j h => ?_, L, hregW, hregZ, hone⟩
  fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | skip
  exacts [⟨g₁W, g₁Z⟩, ⟨hgW, hgZ⟩, ⟨g₁₂W, g₁₂Z⟩]

end FurtherProofs.LensSpaceIntegral
