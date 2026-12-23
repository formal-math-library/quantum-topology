/-
A triple can be stabilised with a thin triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Moves.DualRegular
import Canon.Lemmas.FloerAnalysis.TR.Proofs.EdgeRegularity
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.LowCrossings
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.ThinMarks

/-!
# Points of stabilisation of a triple

On a triple with one basepoint let the domains of low index between selected generators be bounded.
For regular paths and a regular family over the triangle, all points off the circles and a finite
set are points of stabilisation if the tuples near them are in the open set of the data.  When the
path of the first two families is the complex structure near the ends of its interval, a thin triple
with marked points near its lower circle has polygons that pass these points at times at which the
structures are the complex structure.

## Main results

* `FurtherProofs.NeckTriangles.exists_isQuietDisc`: such points near the basepoint.
* `FurtherProofs.NeckTriangles.exists_neckPoint`: they are points of stabilisation.
* `FurtherProofs.NeckTriangles.exists_isRegularPath_eq_I`: the path.
* `FurtherProofs.NeckTriangles.exists_tripleSetup`: the thin triple, for two given paths.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
  FurtherTheory.FloerNaturality

open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.NeckTriangles

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {V : ∀ i j, Set (D.Generator i j)}

/-- The discs of low index of a regular path are regular. -/
theorem isLowRegular_of_isRegularPath {p : ℝ≥0∞} [Fact (1 ≤ p)] {i j : Fin 3} {hij : i ≠ j}
    {P : D.PathOn} (h : Δ.IsRegularPath p i j hij P) :
    IsLowRegular (D := D.pair i j hij) p univ P := fun x _ y _ φ _ _ _ u hu ⟨z, z', hne⟩ =>
  h.isMinusRegular x y φ u hu <| by
    by_contra! hc
    exact hne ((hc z).trans (hc z').symm)

variable (Δ) in
/-- A coordinate disc off the circles and the basepoints such that the tuples with a point in it are
in the open set of the data. -/
structure IsQuietDisc (c₀ : BoundaryCoordinates D.Surface 1) : Prop where
  /-- Its image is the disc of radius four. -/
  target : (c₀.coord 0).target = ball 0 4
  /-- The disc avoids the circles and the basepoints. -/
  disjoint : Disjoint (c₀.coord 0).source (circleUnion D ∪ range D.w)
  /-- The tuples with a point in it are in the open set of the data. -/
  mem_nearDiagonal : ∀ x : SymmetricProductSpace D.Surface D.d,
    (∃ a ∈ points x, a ∈ (c₀.coord 0).source) → x ∈ Δ.nearDiagonal

variable (Δ) in
/-- There is a quiet disc near every basepoint, with its centre off a given finite set. -/
theorem exists_isQuietDisc (m : Fin D.k) {E : Set D.Surface} (hE : E.Finite) :
    ∃ c₀, IsQuietDisc Δ c₀ ∧ c₀.point 0 ∉ E ∧
      c₀.point 0 ∈ connectedComponentIn (circleUnion D)ᶜ (D.w m) := by
  have : LocallyConnectedSpace D.Surface := ChartedSpace.locallyConnectedSpace ℂ D.Surface
  obtain ⟨hV, -, hdiv, -⟩ := Δ.data_conditions
  have hw₀ : D.w m ∈ (circleUnion D)ᶜ := D.w_notMem_familySet m
  obtain ⟨W, hWo, hwW, hWV⟩ := Stab.exists_isOpen_divisor_subset hV (w := D.w m)
    fun t ⟨j, hj⟩ => hdiv ⟨t, ⟨j, hj ▸ Δ.w_mem m⟩, rfl⟩
  let C := connectedComponentIn (circleUnion D)ᶜ (D.w m)
  have hCW : IsOpen (W ∩ C) := hWo.inter (isClosed_iUnion_of_finite
    fun i => isClosed_familySet D.isCurveFamily_curve i).isOpen_compl.connectedComponentIn
  let e := chartAt ℂ (D.w m)
  have hinf : (W ∩ C).Infinite := ((infinite_of_mem_nhds (e (D.w m))
      ((e.isOpen_image_of_subset_source (e.open_source.inter hCW) inter_subset_left).mem_nhds
        (mem_image_of_mem e ⟨mem_chart_source ℂ _, hwW,
          mem_connectedComponentIn hw₀⟩))).of_image e).mono inter_subset_right
  obtain ⟨q, ⟨hqW, hqC⟩, hq⟩ : ∃ q ∈ W ∩ C, q ∉ range D.w ∪ E := by
    by_contra! h
    exact hinf (((finite_range _).union hE).subset h)
  obtain ⟨c₀, rfl, h₀, hc₀⟩ := Stab.exists_coordinates
    (hCW.inter (finite_range D.w).isClosed.isOpen_compl)
    (show q ∈ (W ∩ C) ∩ (range D.w)ᶜ from ⟨⟨hqW, hqC⟩, fun h => hq (Or.inl h)⟩)
  exact ⟨c₀, ⟨h₀, disjoint_left.2 fun x hx h => h.elim
    (connectedComponentIn_subset _ _ (hc₀ hx).1.2) (hc₀ hx).2,
    fun x ⟨a, ha, hac⟩ => hWV x ⟨a, ha, (hc₀ hac).1.1⟩⟩, fun h => hq (Or.inr h), hqC⟩

/-- **Points of stabilisation**: the centres of all quiet discs, off a finite set. -/
theorem exists_neckPoint (hk : D.k = 1) {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
    {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
    (hJ : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j))
    (hK : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      Δ.IsRegularFamily 3 J 0 1 2 K) :
    ∃ F : Set D.Surface, F.Finite ∧ ∀ c₀, IsQuietDisc Δ c₀ → c₀.point 0 ∉ F →
      ∃ (S : NeckPoint Δ J K V) (l : ℝ), Stab.IsShrunkCoordinate S.coord c₀ l ∧
        S.coord.point 0 = c₀.point 0 := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  choose F hF hcr using fun i j (h : i < j) => exists_finite_crossings (D := D.pair i j h.ne)
    (A := Δ.pairData i j h.ne) (J := J i j) (G := V i j) (hJ i j h).path
    (fun x hx y hy => finite_disc_of_hasLowDomainBound (A := Δ.pairData i j h.ne)
      (isLowRegular_of_isRegularPath (hJ i j h)) hp hp' (hJ i j h).path hk (hN' i j h) hx hy)
    fun x _ y _ φ μ hμ u hu hne => (hJ i j h).hasPositiveIndex hp hp' x y φ u hu hne μ hμ
  have hfin := finite_setOf_isLowTriangle hk hN hp hp' hJ hK
  obtain ⟨T, -, hfam⟩ := hK.2
  obtain ⟨F', hF', hcr'⟩ := exists_finite_triangle_crossings hfam hfin
    fun u ⟨x, _, y, _, v, _, ψ, _, _, _, hu⟩ => ⟨x, y, v, ψ, hu⟩
  refine ⟨(⋃ i, ⋃ j, ⋃ h : i < j, F i j h) ∪ F', (finite_iUnion fun i => finite_iUnion fun j =>
    finite_iUnion fun h => hF i j h).union hF', fun c₀ h₀ hq => ?_⟩
  obtain ⟨hqF, hqF'⟩ := not_or.1 hq
  have hdis : ∀ x ∈ (c₀.coord 0).source, x ∉ circleUnion D ∪ range D.w := fun x hx h =>
    disjoint_left.1 h₀.disjoint hx h
  have hoff : c₀.point 0 ∉ circleUnion D := fun h => hdis _ (c₀.point_mem 0) (Or.inl h)
  have hqV : ∀ x : SymmetricProductSpace D.Surface D.d, c₀.point 0 ∈ points x →
      x ∈ Δ.nearDiagonal := fun x hx => h₀.mem_nearDiagonal x ⟨_, hx, c₀.point_mem 0⟩
  have hpair : ∀ {i j} (h : i ≠ j), ∀ q ∉ circleUnion D,
      q ∈ offCurves (range ∘ (D.pair i j h).lower) (range ∘ (D.pair i j h).upper) :=
    fun h q hq h' => h'.elim (fun h' => let ⟨k, hk⟩ := mem_iUnion.1 h'; D.notMem_circle hq _ k hk)
      fun h' => let ⟨k, hk⟩ := mem_iUnion.1 h'; D.notMem_circle hq _ k hk
  -- the crossing tuples
  choose X hX hXu using fun i j (h : i < j) => hcr i j h (c₀.point 0)
    (fun h' => hqF (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨h, h'⟩⟩⟩))
    (hpair h.ne _ hoff) hqV
  obtain ⟨X', hX', hXu', hR⟩ := hcr' _ hqF' hoff hqV
  have hY : ((⋃ i, ⋃ j, ⋃ h : i < j, (X i j h : Set (SymmetricProductSpace D.Surface D.d))) ∪
      X').Finite := (finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun h =>
    (X i j h).finite_toSet).union X'.finite_toSet
  have hXY : ∀ ξ ∈ hY.toFinset, c₀.point 0 ∈ points ξ ∧ (points ξ).Nodup ∧
      ∀ a ∈ points ξ, a ∉ Δ.marked := fun ξ hξ => by
    rcases hY.mem_toFinset.1 hξ with h | h
    · simp only [mem_iUnion] at h
      obtain ⟨i, j, hij, h⟩ := h
      exact hX i j hij ξ h
    · exact hX' ξ h
  obtain ⟨c, l, G, hl, hSp, hXc, hGo, hwG, hGV, hGc, hXG⟩ := exists_guard (D := D.pair 0 1
    (by decide)) (Δ.pairData 0 1 (by decide)) c₀ h₀.target
    (fun h => hdis _ (c₀.point_mem 0) (Or.inr h)) (X := hY.toFinset) fun ξ hξ => (hXY ξ hξ).2.2
  have hsub : (c.coord 0).source ⊆ (c₀.coord 0).source := fun x hx => ((hl.mem_source x).1 hx).1
  obtain ⟨z, hz, hzp⟩ := Δ.meetsEveryRegion _ hoff
  refine ⟨{
    coord := c
    crossings := hY.toFinset
    target := hl.target
    base := z
    base_mem := hz
    regular_path := hJ
    regular_family := hK
    disjoint := disjoint_left.2 fun x hx => hdis x (hsub hx)
    source_subset := source_subset_connectedComponentIn hl.target
      (fun x hx h => hdis x (hsub hx) (Or.inl h)) (hSp ▸ connectedComponentIn_eq hzp ▸
        mem_connectedComponentIn hoff)
    mem_nearDiagonal := fun x ⟨a, ha, hac⟩ => h₀.mem_nearDiagonal x ⟨a, ha, hsub hac⟩
    points_crossing := fun ξ hξ => ⟨hSp ▸ (hXY ξ hξ).1, (hXY ξ hξ).2.1, hXc ξ hξ⟩
    notMem_marked := fun ξ hξ a ha _ => (hXY ξ hξ).2.2 a ha
    guard := G
    isOpen_guard := hGo
    range_w_subset_guard := hwG
    guard_nearDiagonal := hGV
    disjoint_guard := hGc
    notMem_guard := hXG
    disc_mem_crossings := ?_
    triangle_mem_crossings := fun u hu z hz => ?_
    time_lt := ?_ }, l, hl, hSp⟩
  · intro i j hij u ⟨hne, x, hx, y, hy, φ, μ, hμ, hμ1, hu⟩ z hz
    obtain ⟨-, hW, -, -⟩ := id hu
    rw [hSp] at hz
    have hz1 : ‖(z : ℂ)‖ < 1 := by
      refine (mem_closedBall_zero_iff.1 z.2).lt_of_ne fun h1 => ?_
      rcases le_total 0 (z : ℂ).re with hre | hre
      · exact notMem_points_of_mem_torus (D.notMem_circle hoff i) (hW.2.2.1 z h1 hre) hz
      · exact notMem_points_of_mem_torus (D.notMem_circle hoff j) (hW.2.2.2 z h1 hre) hz
    have hval : stripForm u (Complex.equivRealProdCLM (stripInv z)) = u z := by
      rw [StripDisc.stripForm_eq, ContinuousLinearEquiv.symm_apply_apply, stripMap_stripInv hz1]
      exact dif_pos z.2
    refine hY.mem_toFinset.2 (Or.inl (mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨j, mem_iUnion.2 ⟨hij, ?_⟩⟩⟩))
    rw [← hval] at hz ⊢
    exact hXu i j hij x hx y hy φ μ hμ hμ1 u hu hne _ ⟨⟨by simpa using (re_stripInv_pos hz1).le,
      by simpa using (re_stripInv_lt_one hz1).le⟩, mem_univ _⟩ hz
  · exact hY.mem_toFinset.2 (Or.inr (hXu' u hu z (hSp ▸ hz)))
  · obtain ⟨R, hR, h⟩ := hR
    exact ⟨R, hR, fun u hu z hz => h u hu z (hSp ▸ hz)⟩

variable (Δ)

/-- **A regular path that is the complex structure near the ends** of its interval. -/
theorem exists_isRegularPath_eq_I {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) {i j : Fin 3}
    (hij : i ≠ j) : ∃ P : D.PathOn, Δ.IsRegularPath p i j hij P ∧ ∀ s ∈ Icc (0 : ℝ) 1, 3 / 4 < s →
      ∀ (x : SymmetricProductSpace D.Surface D.d) (v : Fin D.d → ℂ), P s x v = Complex.I • v := by
  obtain ⟨⟨⟨P, hP⟩, hI⟩, hreg⟩ := TR.exists_regular_path_eq_I_on (Δ.pairData i j hij) hp hp'
    (TR.hasDiscIndex_of_smooth hp hp' (TR.hasSmoothDiscs _)) (S := Ici (3 / 4)) isClosed_Ici
    (by norm_num)
  have hmin : (D.pair i j hij).IsMinusRegular p P := fun x y φ u ⟨_, hW, _, hhol⟩ hne =>
    hreg x y u ⟨hW, hhol⟩ (exists_apply_ne_apply (Or.inl hW.1) hne)
  exact ⟨P, ⟨hP, fun _ x y u hu hne => hreg x y u hu hne, fun hP' x y u hu hne =>
    hmin.dual x y _ u ⟨hP'.1, hu.1, rfl, hu.2⟩ (by
      obtain ⟨z, z', hzz⟩ := hne
      by_contra! hc
      exact hzz ((hc z).trans (hc z').symm))⟩, fun s hs hs' => hI s hs hs'.le⟩

/-- **Points of stabilisation with the circles of a thin triple**, for two given paths of a triple
with one basepoint: the centres of all quiet discs, off a finite set. -/
theorem exists_tripleSetup (hk : D.k = 1) {N : ℕ} (hN : HasLowTriangleBound D V N)
    (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N) {P Q : D.PathOn}
    (hP : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      Δ.IsRegularPath 3 1 2 (by decide) P)
    (hQ : haveI : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
      Δ.IsRegularPath 3 0 2 (by decide) Q) {h : ℝ} (h0 : 0 < h) (h1 : h ≤ 1 / 8) :
    ∃ (J : Fin 3 → Fin 3 → D.PathOn) (K : D.FamilyOn) (F : Set D.Surface), J 1 2 = P ∧ J 0 2 = Q ∧
      F.Finite ∧ ∀ c₀, IsQuietDisc Δ c₀ → c₀.point 0 ∉ F →
        ∃ (q : Fin 3 → ℂ) (R : ℝ) (hq : IsThinMarking h q R)
          (S : TripleSetup Δ J K V (thinCircles h0 h1 hq)) (l : ℝ),
          Stab.IsShrunkCoordinate S.coord c₀ l ∧ S.coord.point 0 = c₀.point 0 := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  -- the paths and the family
  obtain ⟨P₀, hP₀, hI⟩ := exists_isRegularPath_eq_I Δ hp hp' h01
  let J : Fin 3 → Fin 3 → D.PathOn := fun i j => if i = 0 then (if j = 1 then P₀ else Q) else P
  have hJ : ∀ i j (h : i < j), Δ.IsRegularPath 3 i j h.ne (J i j) := fun i j h => by
    fin_cases i <;> fin_cases j <;> first | exact absurd h (by decide) | assumption
  obtain ⟨⟨K₀, hK₀⟩, G, -, hd, hG⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles h01 h12
    h02 hP₀.path hP.path hQ.path hp hp' (fun T _ => Δ.hasTriangleCoefficients h01 h12 _ _ _ T)
    (fun T _ => Δ.hasTriangleFredholm h01 h12 h02 hP₀.path hP.path hQ.path hp hp' T) 1 le_rfl
  obtain ⟨⟨K, hfam⟩, hK, -⟩ := hd.exists_mem_open isOpen_univ ⟨⟨K₀, hK₀⟩, mem_univ _⟩
  have hreg : Δ.IsRegularFamily 3 J 0 1 2 K := ⟨hG _ hK, 1, le_rfl, hfam⟩
  -- the point, off the values of the triangles at one time
  obtain ⟨q, z₀, hq⟩ := exists_thinMarks h0 h1 1
  have hfin := finite_setOf_isLowTriangle hk hN hp hp' hJ hreg
  obtain ⟨F, hF, hpt⟩ := exists_neckPoint hk hN hN' hJ hreg
  refine ⟨J, K, F ∪ ⋃ u ∈ {u | IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u},
    {a | a ∈ points (u z₀)}, rfl, rfl, hF.union (hfin.biUnion fun u _ =>
      Multiset.finite_toSet (points (u z₀))), fun c₀ h₀ hc₀ => ?_⟩
  obtain ⟨hcF, hS⟩ := not_or.1 hc₀
  obtain ⟨S, l, hl, hSp⟩ := hpt c₀ h₀ hcF
  rw [← hSp] at hS
  have hU : ∀ᶠ z in 𝓝 z₀, ∀ u ∈ {u | IsLowTriangle K (V 0 1) (V 1 2) (V 0 2) 0 u},
      S.coord.point 0 ∉ points (u z) := (eventually_all_finite hfin).2 fun u hu =>
    u.continuous.continuousAt.eventually ((isClosed_setOf_mem_points _).isOpen_compl.mem_nhds
      fun h => hS (mem_biUnion hu h))
  obtain ⟨R, hR, hT, hD⟩ := (hq _ hU).exists
  have hmem : ∀ z : closedBall (0 : ℂ) 1, 3 / 4 < stripCoordinate z →
      stripCoordinate z ∈ Icc (0 : ℝ) 1 := fun z hz =>
    stripCoordinate_mem_Icc_of_norm_le (mem_closedBall_zero_iff.1 z.2)
      (fun h => by norm_num [h, stripCoordinate] at hz)
      fun h => by norm_num [h, stripCoordinate] at hz
  refine ⟨q, R, hR, { S with
    family_eq_I := fun e he z hz x v => ?_
    path_eq_I := fun i j hij e he z hz x v => ?_
    triangle_notMem := fun e he u hu z hz hzm =>
      (hT e ((isTriangle_thinCircles_iff h0 h1 hR).1 he) z hzm).1 u hu hz }, l, hl, hSp⟩
  · obtain ⟨-, h2, h3, h4⟩ := hT e ((isTriangle_thinCircles_iff h0 h1 hR).1 he) z hz
    rw [hfam.2.2.1 z h2 h3]
    exact hI _ (hmem z h4) h4 x v
  · obtain ⟨⟨a, b, -, hW⟩, hol⟩ := he
    by_cases hj : j = 2
    · subst hj
      refine absurd ?_ (disjoint_left.1 ((thinCircles h0 h1 hR).markDiscs_disjoint i) hz)
      rw [eq_of_thinTriple_upper hij hW hol z ⟨1, by simp⟩]
      exact hW.2.2.1 _ (by simp) (by simp)
    · obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
      have h4 := hD e ⟨⟨a, b, hW⟩, hol⟩ z hz
      exact hI _ (hmem z h4) h4 x v

end FurtherProofs.NeckTriangles

end
