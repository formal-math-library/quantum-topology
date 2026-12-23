/-
Biholomorphic marked surfaces have the same triangle maps.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.SideMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.CopiedPaths
import Canon.Lemmas.FurtherProofs.NeckTriangles.TriangleTransport

/-!
# Triangle maps over biholomorphic marked surfaces

When a biholomorphism carries the marking of one surface to that of another, it carries regular
paths to regular paths, top generators to top generators, and regular families over the triangle to
regular families with as many triangles.  So the two surfaces have the same triangle maps.

## Main results

* `FurtherProofs.FloerNaturality.IsCopy.isRegularPath`: copies of regular paths are regular.
* `FurtherProofs.FloerNaturality.exists_isRegularFamily_of_isCopy`: regular families are copied,
  with the numbers of triangles.
* `FurtherProofs.FloerNaturality.isUpperRule_of_isCopy`: a triangle map over a marked surface is
  one over each copy of it.
-/

open Set Function Metric Filter HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FurtherTheory.FloerNaturality HeegaardFloer.PathCoefficients FloerAnalysis.SymFamily
open FloerTheory.TriangleEdges (cornerSum)
open FloerAnalysis.Transport (symMap symMap_mk symMap_mem_torus_iff)
open FurtherProofs.NeckTriangles (isRegularTriangle_of_intertwines)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} {Z Z' : MarkedSurface M.Surface} {Δ : MultiAnalyticData M}
  {i j l : Fin N} {P : MarkedPath Z} {P' : MarkedPath Z'} {m : Fin M.k}

section Biholomorphism

variable {σ : Z.Carrier ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Z'.Carrier} (hσ : ∀ p, σ (Z.map p) = Z'.map p)

include hσ

variable (Δ) in
/-- Two biholomorphic marked surfaces form a constant family. -/
theorem isTrivialisedFamily_const :
    IsTrivialisedFamily (T := fun _ : ℝ => Z'.Carrier) (fun _ => Z.map.symm.trans Z'.map)
      (fun _ => realDiffeomorph (symMap (d := M.d) σ)) (markedMultiData Z Δ).metric
      (fun _ => (markedMultiData Z' Δ).metric) univ 0 ∅ := by
  have hh : ∀ x, Z.map.symm.trans Z'.map x = σ x := fun x =>
    (hσ _).symm.trans (congrArg σ (Z.map.apply_symm_apply x))
  have hmk : ∀ p : Fin M.d → Z.Carrier, realDiffeomorph (symMap (d := M.d) σ)
      (SymmetricProductSpace.mk p) =
        SymmetricProductSpace.mk fun k => Z.map.symm.trans Z'.map (p k) := fun p =>
    (symMap_mk σ p).trans (congrArg _ (funext fun k => (hh (p k)).symm))
  refine ⟨isOpen_univ, mem_univ _, isClosed_empty, fun _ _ p _ => hmk p, hmk,
    fun _ _ => isInvariantI_markedMetric Z' Δ, fun _ _ x v w => ?_, ?_, fun x₀ => ?_⟩
  · obtain ⟨x, rfl⟩ := Z.map.surjective x
    obtain ⟨v, rfl⟩ := mfderiv_surjective Z.map x v
    obtain ⟨w, rfl⟩ := mfderiv_surjective Z.map x w
    have hd : ∀ v : ℂ, (show ℂ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Z.map.symm.trans Z'.map) (Z.map x)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z.map x v)) = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) Z'.map x v := fun v => by
      rw [show ⇑Z'.map = Z.map.symm.trans Z'.map ∘ Z.map from
        funext fun y => (congrArg Z'.map (Z.map.symm_apply_apply y)).symm]
      exact (DFunLike.congr_fun (mfderiv_comp x
        ((Z.map.symm.trans Z'.map).mdifferentiable (by simp) _)
        (Z.map.mdifferentiable (by simp) x)) v).symm
    have key : ∀ y y' : Z'.Carrier, y = y' → ∀ v w : ℂ,
        (markedMultiData Z' Δ).metric.inner y v w = (markedMultiData Z' Δ).metric.inner y' v w := by
      rintro y _ rfl v w
      rfl
    refine (key _ _ (congrArg Z'.map (Z.map.symm_apply_apply x)) _ _).trans ?_
    exact ((congrArg₂ (fun p q : ℂ => (markedMultiData Z' Δ).metric.inner (Z'.map x)
      (Complex.I * p) q) (hd v) (hd w)).trans (metric_markedMultiData Z' Δ x v w)).trans
        (metric_markedMultiData Z Δ x v w).symm
  · have e : (fun q : ℝ × (Fin M.d → Z.Carrier) => tupleMap (fun _ : ℝ => Z.map.symm.trans Z'.map)
        (fun _ => realDiffeomorph (symMap (d := M.d) σ)) q.1 q.2) =
          fun q => SymmetricProductSpace.mk q.2 := funext fun q =>
      (realDiffeomorph (symMap (d := M.d) σ)).symm_apply_eq.2 (hmk q.2).symm
    rw [e]
    exact (contMDiff_mk_real.comp contMDiff_snd).contMDiffOn
  · have e : pullbackPath (realDiffeomorph (symMap (d := M.d) σ))
        (complexStructurePath (SymmetricProductSpace Z'.Carrier M.d)) =
          complexStructurePath (SymmetricProductSpace Z.Carrier M.d) :=
      (eq_pullbackPath (intertwines_smul_I (symMap (d := M.d) σ))).symm
    simp only [e]
    exact (contDiffOn_coefficients
      ((markedMultiData Z Δ).pairData _ _ (zero_ne_one_index M)).isPath_complexStructurePath.1.2
        x₀).comp contDiff_snd.contDiffOn fun b hb => hb.2

/-- A copy of a path is its image at the times between zero and one. -/
theorem IsCopy.eqOn (h : IsCopy P P') :
    EqOn P' (pullbackPath (realDiffeomorph (symMap (d := M.d) σ)).symm P) (Icc 0 1) := by
  obtain ⟨τ, hτ, e⟩ := h
  obtain rfl : τ = σ := Diffeomorph.ext fun x => by
    obtain ⟨x, rfl⟩ := Z.map.surjective x
    exact (hτ x).trans (hσ x).symm
  refine fun s hs => funext fun y => ContinuousLinearMap.ext fun v => ?_
  obtain ⟨x, rfl⟩ := (realDiffeomorph (symMap (d := M.d) τ)).surjective y
  obtain ⟨v, rfl⟩ := mfderiv_surjective (realDiffeomorph (symMap (d := M.d) τ)) x v
  exact (e s hs x v).symm.trans
    ((intertwines_pullbackPath (realDiffeomorph (symMap (d := M.d) τ)).symm P).symm s x v)

end Biholomorphism

/-- The reversed path of a copy is a copy of the reversed path. -/
theorem IsCopy.reverse (h : IsCopy P P') : IsCopy (Duality.reversePath 𝓘(ℝ, Fin M.d → ℂ) P)
    (Duality.reversePath 𝓘(ℝ, Fin M.d → ℂ) P') :=
  h.imp fun _ h => ⟨h.1, fun s hs => h.2 (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **Regular families are copied**, with the numbers of triangles. -/
theorem exists_isRegularFamily_of_isCopy (hk : M.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {L : Fin N → Fin N → MarkedPath Z} {L' : Fin N → Fin N → MarkedPath Z'}
    (h₀ : IsCopy (L i j) (L' i j)) (h₁ : IsCopy (L j l) (L' j l)) (h₂ : IsCopy (L i l) (L' i l))
    {K : (markedMulti M Z).FamilyOn} (hK : (markedMultiData Z Δ).IsRegularFamily 3 L i j l K)
    (m : Fin M.k) : ∃ K', (markedMultiData Z' Δ).IsRegularFamily 3 L' i j l K' ∧
      (∀ z, IsCopy (fun _ => K z) fun _ => K' z) ∧
        HaveEqualTriangles (i := i) (j := j) (l := l) m univ univ univ K' K := by
  obtain ⟨σ, hσ, -⟩ := id h₀
  have hF := isTrivialisedFamily_const Δ hσ
  have hbase : ∀ x, Z.map.symm.trans Z'.map x = σ x := fun x =>
    (hσ _).symm.trans (congrArg σ (Z.map.apply_symm_apply x))
  set Φ := realDiffeomorph (symMap (d := M.d) σ) with hΦ
  have hcurve : ∀ i, range ∘ (diagramAt (D := markedMulti M Z) (Δ := markedMultiData Z Δ) hF
      (mem_univ (0 : ℝ))).curve i = range ∘ (markedMulti M Z').curve i := fun i =>
    funext fun k => congrArg range
      (funext fun s => congrArg Z'.map (Z.map.symm_apply_apply (M.curve i k s)))
  obtain ⟨hreg, T, hT, hfam⟩ := hK
  have hV : (dataAt (D := markedMulti M Z) (Δ := markedMultiData Z Δ) hF (mem_univ (0 : ℝ))
      (empty_subset _)).nearDiagonal = (markedMultiData Z' Δ).nearDiagonal :=
    (hF.isInducedOff (empty_subset _) (mem_univ (0 : ℝ))).image_eq.trans
      (image_image_marking Δ.nearDiagonal Z Z')
  have hmarked : (dataAt (D := markedMulti M Z) (Δ := markedMultiData Z Δ) hF (mem_univ (0 : ℝ))
      (empty_subset _)).marked = (markedMultiData Z' Δ).marked := by
    show Z.map.symm.trans Z'.map '' (Z.map '' Δ.marked) = Z'.map '' Δ.marked
    rw [image_image]
    exact image_congr fun x _ => congrArg Z'.map (Z.map.symm_apply_apply x)
  have h := isTriangleFamily_pullbackFamily_symm (D := markedMulti M Z) (Δ := markedMultiData Z Δ)
    hF (mem_univ (0 : ℝ)) (empty_subset _) i j l (isTriangleFamilyThrough_base hF hbase hfam)
  rw [hV, hmarked, hcurve i, hcurve j, hcurve l] at h
  have : CompactSpace (SymmetricProductSpace Z.Carrier M.d) :=
    compactSpace_symmetricProduct ((markedMulti M Z).pair i j hij)
  have : SecondCountableTopology (SymmetricProductSpace Z.Carrier M.d) :=
    secondCountableTopology_symmetricProduct ((markedMulti M Z).pair i j hij)
  refine ⟨pullbackFamily Φ.symm K, ⟨?_, T, hT, h.1, h.2.1, fun z hz hz' => ?_, fun z hz hz' => ?_,
    fun z hz hz' => ?_⟩, fun z => ⟨σ, hσ, fun s _ =>
      (intertwines_pullbackPath Φ.symm fun _ => K z).symm s⟩, fun x _ y _ v _ n => ?_⟩
  · have ht : ∀ i x, Φ x ∈ torus (range ∘ (diagramAt (D := markedMulti M Z)
        (Δ := markedMultiData Z Δ) hF (mem_univ (0 : ℝ))).curve i) ↔
          x ∈ torus (range ∘ (markedMulti M Z).curve i) := fun i x =>
      symMap_mem_torus_iff (π := Equiv.refl _) (fun k =>
        (range_comp (Z.map.symm.trans Z'.map) ((markedMulti M Z).curve i k)).trans
          (image_congr fun x _ => hbase x)) x
    rw [← hcurve i, ← hcurve j, ← hcurve l]
    intro x y v ψ w hw
    obtain ⟨x, rfl⟩ := Φ.surjective x
    obtain ⟨y, rfl⟩ := Φ.surjective y
    obtain ⟨v, rfl⟩ := Φ.surjective v
    obtain ⟨ψ, u, hu, rfl⟩ := exists_comp_eq (D := markedMulti M Z) (Δ := markedMultiData Z Δ) hF
      (empty_subset _) (mem_univ (0 : ℝ)) hw
    exact isRegularTriangle_of_intertwines (Θ := Φ.toHomeomorph.toOpenPartialHomeomorph)
      Φ.contMDiff.contMDiffOn Φ.symm.contMDiff.contMDiffOn (fun z _ => ht i z) (fun z _ => ht j z)
      (fun z _ => ht l z) (by norm_num) ENNReal.ofNat_ne_top (fun _ => mem_univ _) isOpen_univ
      (fun _ => mem_univ _) (fun z _ q _ _ w =>
        (intertwines_pullbackPath Φ.symm (fun _ => K z)).symm 0 q w) (hreg x y v ψ u hu) _
      fun _ => rfl
  · exact (h.2.2.1 z hz hz').trans (h₀.eqOn hσ (stripCoordinate_mem_Icc_of_mem hz)).symm
  · exact (h.2.2.2.1 z hz hz').trans (h₁.eqOn hσ (stripCoordinate_I_mul_mem_Icc hz hz')).symm
  · exact (h.2.2.2.2 z hz hz').trans (h₂.eqOn hσ (stripCoordinate_mem_Icc_of_mem hz)).symm
  · have hw : (markedMulti M Z).w m ∉ ⋃ a, familySet (markedMulti M Z).curve a :=
      (markedMultiData Z Δ).marked_finite_and_off.2 _ ((markedMultiData Z Δ).w_mem m)
    have := triangleLevelCount_comp (D := markedMulti M Z) (Δ := markedMultiData Z Δ) hF
      (empty_subset _) (r := 1) (subset_univ _) (mem_ball_self one_pos) hk hij hjl hil
      (x := (markedPoint M Z i j x).1) (y := (markedPoint M Z j l y).1)
      (v := (markedPoint M Z i l v).1) (K := K) hw n
    rw [hcurve i, hcurve j, hcurve l] at this
    have hp : ∀ {i j} (_ : i ≠ j) (x : M.Generator i j), Φ (markedPoint M Z i j x).1 =
        (markedPoint M Z' i j x).1 := fun {i j} hij x =>
      (congrArg (SymmetricProductSpace.map · _) (funext hbase)).symm.trans
        ((Conjugation.carries_iff_eq (copyMap Z Z') _ _).1
          (carries_markedGenerator (D := M.pair i j hij) x))
    rw [hp hij, hp hjl, hp hil] at this
    exact (congrArg (fun z => triangleLevelCount _ _ _ z _ _ _ _ n)
      (congrArg Z'.map (Z.map.symm_apply_apply (M.w m))).symm).trans this

/-- The discs of a copy of a path are regular when those of the path are. -/
theorem IsCopy.hasRegularDiscs (h : IsCopy P P') {hij : i ≠ j}
    (hP : ((markedMultiData Z Δ).pairData i j hij).IsPath P)
    (hreg : (markedMultiData Z Δ).HasRegularDiscs 3 i j hij P) :
    (markedMultiData Z' Δ).HasRegularDiscs 3 i j hij P' := by
  rintro hP' x y w ⟨hW, hw⟩ ⟨z, z', hz⟩
  obtain ⟨x, rfl⟩ := (markedPoint M Z' i j).surjective x
  obtain ⟨y, rfl⟩ := (markedPoint M Z' i j).surjective y
  obtain ⟨Ψ, hΨ⟩ := exists_equiv_isCarriedClass (a := range ∘ (markedMulti M Z).curve i)
    (b := range ∘ (markedMulti M Z).curve j) (a' := range ∘ (markedMulti M Z').curve i)
    (b' := range ∘ (markedMulti M Z').curve j) (τ := Equiv.refl _) (ρ := Equiv.refl _) rfl
    h.holomorphic.1 h.holomorphic.2 h.intertwinesPaths
    (fun k => range_map_comp (D := M.pair i j hij) (M.curve i k))
    (fun k => range_map_comp (D := M.pair i j hij) (M.curve j k))
    (carries_markedGenerator (D := M.pair i j hij) x)
    (carries_markedGenerator (D := M.pair i j hij) y) (p := 3) (by norm_num) ENNReal.ofNat_ne_top
  obtain ⟨ψ, hψ⟩ := Ψ.surjective (Quot.mk _ ⟨w, hW⟩)
  obtain ⟨u, hu, hconst, hr⟩ := (hΨ ψ).exists_disc w ⟨hP'.1, hW, hψ.symm, hw⟩
  obtain ⟨-, hW', -, hu'⟩ := hu
  exact hr (hreg hP _ _ u ⟨hW', hu'⟩ ⟨z, z', fun e => hz (hconst z z' e)⟩)

/-- **Copies of regular paths are regular.** -/
theorem IsCopy.isRegularPath (h : IsCopy P P') {hij : i ≠ j}
    (hP : (markedMultiData Z Δ).IsRegularPath 3 i j hij P) :
    (markedMultiData Z' Δ).IsRegularPath 3 i j hij P' where
  path := (isNearlySymmetricPathFor_markedMultiData Z' Δ hij).2
    (IsCopy.isPath (D := M.pair i j hij) h
      ((isNearlySymmetricPathFor_markedMultiData Z Δ hij).1 hP.path))
  regular := h.hasRegularDiscs hP.path hP.regular
  regular_reverse := h.reverse.hasRegularDiscs
    (isNearlySymmetricPathFor_reverse _ hP.path) hP.regular_reverse

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Copies of a path have the same top generators. -/
theorem IsCopy.isMarkedTop (h : IsCopy P P') (hjl : j ≠ l)
    {θ : M.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : IsMarkedTop m j l P θ) :
    IsMarkedTop m j l P' θ :=
  isTopGenerator_marked (D := M.pair j l hjl) m (fun x y _ _ n => (congrFun (congrFun (congrFun
    (IsCopy.markedCount_eq (D := M.pair j l hjl) h m univ) ⟨x, trivial⟩) ⟨y, trivial⟩) n).symm) hθ

variable {f : Flavour} {S : ∀ a b : Fin N, Set (M.Generator a b)}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- A triangle map with given numbers of triangles is the same map on the generators of the given
diagram. -/
theorem isReadOn_cornerSum (hjl : j ≠ l)
    {θ : M.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : IsMarkedTop m j l P θ)
    {c : (markedMulti M Z).Generator i j → (markedMulti M Z).Generator j l →
      (markedMulti M Z).Generator i l → ℤ → ZMod 2}
    {c₀ : M.Generator i j → M.Generator j l → M.Generator i l → ℤ → ZMod 2}
    (hc : ∀ x y v, c (markedPoint M Z i j x) (markedPoint M Z j l y) (markedPoint M Z i l v) =
      c₀ x y v) :
    IsReadOn Z (levelMap (fun (x : S i j) (v : S i l) => cornerSum c₀ θ x.1 v.1) f.levels)
      (levelMap (cornerSum (fun (x : markedPoint M Z i j '' S i j)
          (y : torsionGenerators (markedMulti M Z) m j l) (v : markedPoint M Z i l '' S i l) =>
        c x y v) (torsionPart (D := markedMulti M Z) m
          (relabel (ZMod 2) _ (markedPoint M Z j l) θ))) f.levels) := by
  refine isReadOn_levelMap fun x v n => ?_
  have h := cornerSum_ofBlock (c := c) (torsionPart (D := markedMulti M Z) m
      (relabel (ZMod 2) _ (markedPoint M Z j l) θ))
    (markedPoint M Z i j x) (markedPoint M Z i l v) n
  rw [ofBlock_torsionPart hjl hθ] at h
  refine h.symm.trans ((Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
    fun _ _ _ => add_mul _ _ _).trans (Finsupp.sum_congr fun y _ => congrArg (_ * ·) ?_))
  exact congrFun (hc _ _ _) _

/-- **Triangle maps over biholomorphic marked surfaces** are the same. -/
theorem isUpperRule_of_isCopy (hk : M.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    {R : MarkedPath Z} {R' : MarkedPath Z'} (hP : IsCopy P P') (hR : IsCopy R R')
    {φ : (S i j × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S i l × f.levels →₀ ZMod 2)}
    (hφ : IsUpperRule hjl m f S Z Δ P R φ) : IsUpperRule hjl m f S Z' Δ P' R' φ := by
  obtain ⟨_, ⟨Q, θ, c, hQ, hθ, hc, rfl⟩, e⟩ := hφ
  obtain ⟨θ, rfl⟩ := (bijective_relabel (markedPoint M Z j l)).2 θ
  obtain ⟨Q', hQ'⟩ := hP.exists_isCopy Q
  let c₀ : M.Generator i j → M.Generator j l → M.Generator i l → ℤ → ZMod 2 := fun x y v =>
    c (markedPoint M Z i j x) (markedPoint M Z j l y) (markedPoint M Z i l v)
  obtain rfl : φ = levelMap (fun (x : S i j) (v : S i l) => cornerSum c₀ θ x.1 v.1) f.levels :=
    LinearMap.ext fun x =>
      (bijective_relabel (R := ZMod 2) (L := f.levels) ((markedPoint M Z i l).image (S i l))).1
        ((LinearMap.congr_fun e x).symm.trans
          (LinearMap.congr_fun (isReadOn_cornerSum hjl hθ fun _ _ _ => rfl) x))
  let c' : (markedMulti M Z').Generator i j → (markedMulti M Z').Generator j l →
      (markedMulti M Z').Generator i l → ℤ → ZMod 2 := fun x y v =>
    c₀ ((markedPoint M Z' i j).symm x) ((markedPoint M Z' j l).symm y)
      ((markedPoint M Z' i l).symm v)
  have hc' : ∀ x y v, c' (markedPoint M Z' i j x) (markedPoint M Z' j l y)
      (markedPoint M Z' i l v) = c₀ x y v := fun x y v => by simp only [c', Equiv.symm_apply_apply]
  have hθ' := hQ'.isMarkedTop hjl hθ
  refine ⟨_, ⟨Q', _, c', hQ'.isRegularPath hQ, hθ', fun b => ?_, rfl⟩,
    isReadOn_cornerSum hjl hθ' hc'⟩
  obtain ⟨K, hK, hKc⟩ := hc b
  obtain ⟨K', hK', -, hn⟩ := exists_isRegularFamily_of_isCopy hk hij hjl hil
    (L' := trianglePaths (D := markedMulti M Z') i l P' Q' R')
    ((congrArg₂ IsCopy (trianglePaths_fst _ _ _ hjl) (trianglePaths_fst _ _ _ hjl)).mpr hP)
    ((congrArg₂ IsCopy (trianglePaths_snd _ _ _ hij) (trianglePaths_snd _ _ _ hij)).mpr hQ')
    ((congrArg₂ IsCopy (trianglePaths_top _ _ _) (trianglePaths_top _ _ _)).mpr hR) hK m
  refine ⟨K', hK', ?_⟩
  rintro _ ⟨x, hx, rfl⟩ y hy _ ⟨v, hv, rfl⟩ n hnb
  rw [← image_markedPoint_torsionGenerators m hjl Z'] at hy
  obtain ⟨y, hy, rfl⟩ := hy
  rw [hc']
  exact (hn x trivial y trivial v trivial n).trans (hKc _ (mem_image_of_mem _ hx) _
    (image_markedPoint_torsionGenerators m hjl Z ▸ mem_image_of_mem _ hy) _
      (mem_image_of_mem _ hv) n hnb)

end FurtherProofs.FloerNaturality
