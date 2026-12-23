/-
The two-handle that cancels a one-handle, near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.ChangeInverses
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.Cancellation
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopContinuation
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.LoopValues
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.NeckPoints

/-!
# Cancelling handles near a long neck

Stabilise a triple with the circles of a thin triple, near a long neck.  The first two thin circles
cross twice, so the complex of the first two families is made of two copies of the old one: a
subcomplex at the upper crossing, and a quotient at the lower one.  The third thin circle crosses
each of the others once, so on the subcomplex the map of the last two families is that of the old
triple.  When the old families are related, it is an equivalence there.  The action of a loop across
the neck carries the subcomplex to the quotient, and so makes up what the map leaves out.

## Main results

* `FurtherProofs.NeckTriangles.MarkedCircles.IsThinTriple.isExtensionCount`: the two copies.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_exists_upperFamily`: regular families with
  the triangles of the old triple at the upper crossing.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_comp_upperPart`: the map on the subcomplex.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_splitsOff`: the map of the last two
  families splits off the action of the loop.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerTheory.TriangleEdges (cornerSum)
open scoped NNReal ENNReal Real

noncomputable section

namespace FurtherProofs

open NeckTriangles

namespace FloerNaturality

/-- Coefficients that join each generator of one part to the same one of another part. -/
theorem partOn_comp_levelMap_comp_chainsOn {R G₀ G : Type*} [CommRing R] [DecidableEq G₀] [Finite G]
    {L : Set ℤ} {c : G → G → ℤ → R} (hs : IsSummable c L) {ι ν : G₀ → G} (hν : Injective ν)
    (h : ∀ x y n, c (ι x) (ν y) n = if x = y ∧ n = 0 then 1 else 0) :
    partOn R L hν ∘ₗ (levelMap c L ∘ₗ chainsOn R L ι) = LinearMap.id := by
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨y, j⟩ => ?_
  have e : chainsOn R L ι (Finsupp.single (x, i) r) = Finsupp.single (ι x, i) r :=
    Finsupp.mapDomain_single
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  refine (levelMap_single_apply hs (ι x) i r (ν y) j).trans ?_
  rw [h, LinearMap.id_apply, Finsupp.single_apply, mul_ite, mul_one, mul_zero]
  exact if_congr (by simp [Prod.ext_iff, Subtype.ext_iff, sub_eq_zero]) rfl rfl

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

/-- The relations of the differential of a regular path. -/
theorem IsDiscSetting.pathDifferential_comp {n : ℕ} {M : MultiDiagram n}
    {Δ : MultiAnalyticData M} {a b : Fin n} {hab : a ≠ b} {S : Set (M.Generator a b)} {P : M.PathOn}
    (h : IsDiscSetting (M.pair a b hab) f S) (hk : M.k = 1) (m : Fin M.k)
    (hP : Δ.IsRegularPath 3 a b hab P) :
    pathDifferential m f S P ∘ₗ pathDifferential m f S P = 0 ∧
      pathDifferential m f S P ∘ₗ lowerLevel (ZMod 2) S f.levels =
        lowerLevel (ZMod 2) S f.levels ∘ₗ pathDifferential m f S P := by
  have := FlavourLevels.ordConnected_levels f
  have := (M.pair a b hab).finite_generator
  have hd := h.hasFlavour_discs (m := m) (by norm_num) ENNReal.ofNat_ne_top hk hP
  exact ⟨LinearMap.ext (h.levelDifferential_sq hk m hP hd.isSummable),
    (isEquivariantChainMap_levelMap hd hd hd rfl).1⟩

end FloerNaturality

namespace NeckTriangles

open FloerNaturality

section Maps

variable {D : MultiDiagram 3} {T : MarkedCircles} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)}

section Thin

variable (h : T.IsThinTriple)
include h

/-- The crossings of thin circles have degrees. -/
theorem MarkedCircles.IsThinTriple.exists_degree {i j : Fin 3} (hij : i < j) :
    ∃ τ, T.IsCrossingDegree i j τ := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact ⟨_, isCrossingDegree_thinCircles h0 h1 hq hij⟩

/-- The lower crossing of the two thin circles. -/
theorem MarkedCircles.IsThinTriple.lowerCrossing_mem :
    AngleTorus.proj (π / 2 : ℝ) ∈ range (T.circle 0) ∩ range (T.circle 1) := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  exact ⟨(proj_mem_thin (h := a) _).1 (by simp),
    (proj_mem_thin _).2.1 (by simp [thinHeight_eq_zero_iff])⟩

/-- The third circle crosses the others. -/
theorem MarkedCircles.IsThinTriple.nonempty_crossing {i : Fin 3} (hi : i ≠ 2) :
    (range (T.circle i) ∩ range (T.circle 2)).Nonempty := by
  obtain ⟨a, R, q, h0, h1, hq, rfl⟩ := h.exists_eq
  obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
  · exact ⟨AngleTorus.proj 0, (proj_mem_thin (h := a) _).1 (by simp),
      (proj_mem_thin (h := a) _).2.2 (by simp)⟩
  · exact ⟨AngleTorus.proj (a * Complex.I),
      (proj_mem_thin (h := a) _).2.1 (by simp [thinHeight_zero]),
      (proj_mem_thin (h := a) _).2.2 (by simp)⟩

/-- **The two parts of the complex** of the thin circles near a long neck. -/
theorem MarkedCircles.IsThinTriple.isExtensionCount {m : Fin D.k} {V : Set (D.Generator 0 1)}
    {V' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1)}
    (hV : AreAbove hc hdis T.isTorusSystem V V') {J : D.PathOn}
    {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
    (H : HasCountsAbove hc hdis T m V J P) :
    IsExtensionCount (restrictCoeff (Associativity.discs m J) V V)
      (restrictCoeff (Associativity.discs
        (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P) V' V')
      (restrictCoeff (Associativity.discs m J) V V) (hV.lift h.crossing_mem)
      (hV.lift h.lowerCrossing_mem) := by
  obtain ⟨τ, hτ, hlow⟩ := h.exists_isCrossingDegree
  obtain ⟨h₁, hall⟩ := hlow _ h.lowerCrossing_mem proj_neg_pi_div_two_ne.symm
  refine H.isExtensionCount hV _ _ proj_neg_pi_div_two_ne hall ?_ ?_ ?_ <;> rw [hτ.discIndex_eq]
  · rw [sub_self]
  · rw [sub_self]
  · omega

end Thin

variable {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn} {K : D.FamilyOn}
  {V : ∀ i j, Set (D.Generator i j)} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis T.isTorusSystem)}
  {J' : Fin 3 → Fin 3 → (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis T.isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : T.IsThinTriple) (hk : D.k = 1) (hρ : ρ < 2 * T.radius) {N : ℕ}
  (hN : HasLowTriangleBound D V N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
  (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
  {m : Fin D.k} (hVm : V 1 2 = torsionGenerators D m 1 2) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {θ : D.Generator 1 2 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve 1) (range ∘ D.curve 2) (D.w m) (J 1 2) θ)
  {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
  (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))

include h hs hd hT hk hρ hN hN' hV hVm hθ

/-- **Regular families near a long neck**: for regular paths near those of the neck there are a
regular path at the second vertex, with the top generator over a given one, and a family with the
triangles of the triple at the upper crossing. -/
theorem IsNeckTriple.eventually_exists_upperFamily
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 1 2 (by decide))
      .minus (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2)) :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∃ Q L, Δ'.IsRegularPath 3 1 2 (by decide) Q ∧
        IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 2)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) Q (chainsOn (ZMod 2) (Iic 0)
            (fun x => overGenerator hc hdis T.isTorusSystem x hq) θ) ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P.1 Q P.2) 0 1 2 L ∧
        ∀ x ∈ V 0 1, ∀ y ∈ torsionGenerators D m 1 2, ∀ v ∈ V 0 2, ∀ n,
          triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
            (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
            (overGenerator hc hdis T.isTorusSystem y hq)
            (overGenerator hc hdis T.isTorusSystem v hr) n = triangles m K x y v n := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  obtain ⟨τ, hτ⟩ := hT.exists_degree (i := 1) (j := 2) (by decide)
  obtain ⟨hcard, hpqr⟩ := hT.triangles_eq hq hr
  have h₁ := h.eventually_exists_triangleLevelCount_eq hs hd hT.hasSimpleDiscs
    hT.hasRegularTriangles hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN
    hT.neg_one_le_discIndex hV
  have h₂ := eventually_hasCountsAbove (i := 1) (j := 2) h hd hT.hasSimpleDiscs hT.hasOldDiscs hk
    hρ.le (by decide) hN' (hT.neg_one_le_discIndex 1 2) (hV 1 2 (by decide)) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 h₁
  obtain ⟨E₁, hE₁, E₂, hE₂, hEE⟩ := eventually_prod_iff.1 hE
  obtain ⟨Q, hQ, hQE, hQc⟩ := ((frequently_isRegularPath Δ' h12
    (h.path 1 2 (by decide))).and_eventually (hE₁.and h₂)).exists
  filter_upwards [hA.prod_mk hE₂] with P hP hP₁ hP₂
  obtain ⟨L, hL, hcount⟩ := hAE hP.1 (hEE hQE hP.2) _
    (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
      (J := trianglePaths 0 2 P.1 Q P.2) (by decide) h12 (by decide) (by norm_num)
      ENNReal.ofNat_ne_top hP₁.path hQ.path hP₂.path)
  refine ⟨Q, L, hQ, ?_, hL, fun x hx y hy v hv n => ?_⟩
  · rw [hVm] at hQc
    exact hQc.isTopGenerator hT.hasOldDiscs hk (by decide) hτ hset hQ hq
      (fun s hs hne => absurd (hT.crossing_eq (i := 1) (by decide) hs hq) hne) hθ
  · refine (hcount x hx y (hVm ▸ hy) v hv _ q r hT.crossing_mem hq hr hpqr m n).trans ?_
    rw [hcard, Nat.cast_one, mul_one]

variable {f : Flavour}
include hq

/-- **The two-handle map on the upper part** near a long neck is a change of the upper circles of
the triple. -/
theorem IsNeckTriple.eventually_comp_upperPart
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (V 0 1) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (V 0 2) S₃')
    (H : IsProductSetting D m f .minus f (V 0 1) (torsionGenerators D m 1 2) (V 0 2))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f S₁'
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2) S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ φ φ', IsUpperMap Δ m f H.ne.2.1 (J 0 1) (J 0 2) φ → IsUpperMap Δ' m f H.ne.2.1 P.1 P.2 φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 0 1) f.levels)
          (pathDifferential m f (V 0 1) (J 0 1)) (lowerLevel (ZMod 2) S₃' f.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃' P.2)
          (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hT.crossing_mem))
          (chainsOn (ZMod 2) f.levels (h₃.lift hr) ∘ₗ φ) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  filter_upwards [h.eventually_exists_upperFamily hs hd hT hk hρ hN hN' hV hVm hθ hq hr H'.snd,
    (hcount 0 1 (by decide)).prod_inl _, (hcount 0 2 (by decide)).prod_inr _]
    with P hP k₁ k₃ hP₁ hP₂ φ φ' hφ hφ'
  obtain ⟨Q, L, hQ, hθ', hL, hcount⟩ := hP hP₁ hP₂
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) (hT.exists_degree (i := 1) (j := 2) (by decide)).choose_spec
  have hφ₀ : IsUpperMap Δ m f h12 (J 0 1) (J 0 2) (levelMap (cornerSum
      (fun (x : V 0 1) (y : torsionGenerators D m 1 2) (v : V 0 2) => triangles m K x.1 y.1 v.1)
      (torsionPart m θ)) f.levels) :=
    ⟨J 1 2, θ, _, S.regular_path 1 2 (by decide), hθ,
      isTriangleCount_triangles h01 h12 S.regular_family, rfl⟩
  have hφ₀' : IsUpperMap Δ' m f h12 P.1 P.2 (levelMap (cornerSum
      (fun (x : S₁') (y : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2)
        (v : S₃') => triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1 y.1 v.1)
      (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (chainsOn (ZMod 2) (Iic 0)
        (fun x => overGenerator hc hdis T.isTorusSystem x hq) θ))) f.levels) :=
    ⟨Q, _, _, hQ, hθ', isTriangleCount_triangles h01 h12 hL, rfl⟩
  have e := levelMap_cornerSum_torsionPart hS hq (ofBlock_torsionPart h12 hθ)
    (h₃.bijective_lift hr fun s hs => hT.crossing_eq h02 hs hr) (ι := h₁.lift hT.crossing_mem)
    (a := fun (x : V 0 1) (y : torsionGenerators D m 1 2) (v : V 0 2) =>
      triangles m K x.1 y.1 v.1) (a' := fun (x : S₁')
        (y : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 1 2)
        (v : S₃') =>
      triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1 y.1 v.1)
    (fun x y v n => hcount x.1 x.2 y.1 y.2 v.1 v.2 n) f.levels
  have : Finite ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 1) :=
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 h01).finite_generator
  have hsplit := (hT.isExtensionCount h₁ k₁).isSplitExtension
    (IsDiscSetting.hasFlavour_discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (m := m)
      (by norm_num) ENNReal.ofNat_ne_top H'.fst hk hP₁).isSummable
  exact ((hφ'.areHomotopicAt H' hP₁ hP₂ hφ₀').comp_right hsplit.inclusion).trans (e ▸
      (hφ₀.areHomotopicAt H (S.regular_path 0 1 (by decide)) (S.regular_path 0 2 (by decide))
        hφ).comp_left (k₃.isEquivariantChainMap h₃ hr (fun s hs => hT.crossing_eq h02 hs hr)
          (hT.discIndex_self 0 2 r) f))

end Maps

/-- A marked point of the torus and a basepoint lie on no circle. -/
theorem notMem_familySet_thinCircles {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
    {hc : (c.coord 0).target = ball 0 4}
    {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {η R : ℝ} {z : Fin 3 → ℂ}
    (h0 : 0 < η) (h1 : η ≤ 1 / 8) (hz : IsThinMarking η z R) (a : Fin 3) (m : Fin D.k) :
    let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
    ∀ i, (![newMap c (AngleTorus.proj (z a)), oldMap c (D.w m)] : Fin 2 → M.Surface) i ∉
      ⋃ e, familySet M.curve e := by
  intro M
  have hmark : AngleTorus.proj (z a) ∈ markDiscs (thinCircles h0 h1 hz).mark
      (2 * (thinCircles h0 h1 hz).radius) :=
    mem_image_of_mem _ (mem_iUnion.2 ⟨a, mem_closedBall_self
      (by linarith [(thinCircles h0 h1 hz).radius_pos])⟩)
  exact Fin.forall_fin_two.2 ⟨newMap_notMem_circleUnion _ hmark, M.w_notMem_familySet m⟩

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour}

section Cancelling

variable {η R : ℝ} {z : Fin 3 → ℂ} {h0 : 0 < η} {h1 : η ≤ 1 / 8} {hz : IsThinMarking η z R}
  {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V (thinCircles h0 h1 hz)} {B : ℝ}
  {C : ℝ≥0} {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
  {Δ' : MultiAnalyticData (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)}
  {J' : Fin 3 → Fin 3 →
    (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).PathOn}
  {K' : (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).FamilyOn}
  {Θ : OpenPartialHomeomorph (SymmetricProductSpace (D.Surface ⊕ AngleTorus) (D.d + 1))
    (SymmetricProductSpace (ModelSurface c) (D.d + 1))}
  (h : IsNeckTriple S B C O ρ t χ c hc hdis β Δ' J' K' Θ)
  (hs : HasSplitTriangles S hc hdis K' Θ) (hd : HasSplitDiscs S hc hdis J' Θ)
  (hT : (thinCircles h0 h1 hz).IsThinTriple) (hρ : ρ < 2 * (thinCircles h0 h1 hz).radius) {N : ℕ}
  (hN : HasLowTriangleBound D V N)
  (hN' : ∀ i j (hij : i < j), HasLowDomainBound (D.pair i j hij.ne) (V i j) N)
  (hV : ∀ i j, i < j → ∀ x ∈ V i j, ∀ y, Nonempty (D.DiscClass x y) → y ∈ V i j)
  {m : Fin D.k} (hVm : V 1 2 = torsionGenerators D m 1 2)

include h hs hd hT hρ hN hN' hV hVm

/-- **The two-handle that cancels a one-handle**, near a long neck: its map splits off the action of
the loop across the neck. -/
theorem IsNeckTriple.eventually_splitsOff
    {S₁' : Set ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).Generator 0 1)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem).Generator 0 2)}
    (h₁ : AreAbove hc hdis (thinCircles h0 h1 hz).isTorusSystem (V 0 1) S₁')
    (h₃ : AreAbove hc hdis (thinCircles h0 h1 hz).isTorusSystem (V 0 2) S₃')
    (H : IsHalfSetting D m f 0 {1, 2} (V 0))
    (hm : ∀ y ∈ torsionGenerators D m 1 2, MatchesAlong y (V 0 1) (V 0 2))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m f
      .minus f S₁' (torsionGenerators
        (modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m 1 2) S₃')
    (hw : D.w m ∈ connectedComponentIn (circleUnion D)ᶜ (c.point 0)) :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ φ, IsUpperMap Δ' m f H'.ne.2.1 P.1 P.2 φ →
        SplitsOff (lowerLevel (ZMod 2) S₁' f.levels) (pathDifferential
            (D := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m f S₁' P.1)
          (loopMap (D := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem)
            m f S₁' ![newMap c (AngleTorus.proj (z 1)), oldMap c (D.w m)] P.1)
          (lowerLevel (ZMod 2) S₃' f.levels) (pathDifferential
            (D := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem) m f S₃' P.2)
          φ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hk := H.one
  obtain ⟨q, hq⟩ := hT.nonempty_crossing h12
  obtain ⟨r, hr⟩ := hT.nonempty_crossing h02
  obtain ⟨θ, hθ⟩ := H.side.exists_isTopGenerator hk h12 (by simp) (by simp)
    (S.regular_path 1 2 (by decide))
  obtain ⟨σ, hσ⟩ := H.side.exists_isUpperMap (f := f) (hjl := h12) hk (by simp) (by simp) (V 0 1)
    (V 0 2) (S.regular_path 0 1 (by decide)) (S.regular_path 0 2 (by decide))
  have hinv := H.hasInverseAt_upper (by simp) (by simp) hm (S.regular_path 0 1 (by decide))
    (S.regular_path 0 2 (by decide)) hσ
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  filter_upwards [h.eventually_comp_upperPart hs hd hT hk hρ hN hN' hV hVm hθ hq hr h₁ h₃
      (H.product_upper Δ (by simp) (by simp) h12) H', (hcount 0 1 (by decide)).prod_inl _,
    (hcount 0 2 (by decide)).prod_inr _, (h.eventually_loopDiscs_eq hd hk hρ.le
      (hN' 0 1 (by decide)) (hV 0 1 (by decide)) m hT.crossing_mem hT.lowerCrossing_mem).prod_inl _]
    with P hP k₁ k₃ hl hP₁ hP₂ φ hφ
  have hι := hP hP₁ hP₂ σ φ hσ hφ
  let M := modelMultiDiagram D c hc hdis (thinCircles h0 h1 hz).isTorusSystem
  have : Finite (M.Generator 0 1) := (M.pair 0 1 h01).finite_generator
  -- the complex of the first pair
  have hE := hT.isExtensionCount h₁ k₁
  have hsplit := hE.isSplitExtension (IsDiscSetting.hasFlavour_discs (D := M) (m := m) (by norm_num)
    ENNReal.ofNat_ne_top H'.fst hk hP₁).isSummable
  obtain ⟨hδ, hU⟩ := IsDiscSetting.pathDifferential_comp (M := M) H'.fst hk m hP₁
  -- the map on the subcomplex
  have hb := h₃.bijective_lift hr fun s hs => hT.crossing_eq h02 hs hr
  have hκ := HasHomotopyInverse.of_bijective (k₃.isEquivariantChainMap h₃ hr
    (fun s hs => hT.crossing_eq h02 hs hr) (hT.discIndex_self 0 2 r) f)
    ⟨Finsupp.mapDomain_injective (hb.1.prodMap injective_id),
      Finsupp.mapDomain_surjective (hb.2.prodMap surjective_id)⟩
  obtain ⟨g, hg⟩ := hinv
  obtain ⟨k, hk'⟩ := hκ
  have hoff := notMem_familySet_thinCircles (hc := hc) (hdis := hdis) h0 h1 hz 1 m
  refine hsplit.splitsOff hδ hU (hφ.areHomotopicAt H' hP₁ hP₂ hφ).1
    (.of_homotopic ⟨_, hg.comp hk'⟩ hι.symm)
    (H'.fst.isEquivariantChainMap_loopMap hk hP₁ hoff) ?_
    (H'.top.loopMap_null hk hP₂ hoff (by simp) fun g hg =>
      (pairOff_thinCircles h0 h1 hz hw 1 h02).even_sum hg)
    (hφ.comp_loopMap hoff H' hP₁ hP₂ (pairOff_thinCircles h0 h1 hz hw 1 h12))
  classical
  refine partOn_comp_levelMap_comp_chainsOn
    (H'.fst.hasFlavour_loopDiscs hk hP₁).isSummable hE.injective_quot fun x y n => ?_
  exact (hl x.1 x.2 y.1 y.2 n).trans (by simp only [Subtype.ext_iff])

end Cancelling

end NeckTriangles

end FurtherProofs

end
