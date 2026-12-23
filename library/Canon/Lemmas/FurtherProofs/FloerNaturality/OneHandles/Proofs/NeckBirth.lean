/-
The addition of a circle on both sides, near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckProducts

/-!
# Births near a long neck

Let a torus be added with two circles that cross once, and let the upper one then be exchanged for a
thin translate of the lower one.  Near a long neck the composite of these two maps, followed by the
projection to the generators with the lower crossing, is the triangle map of the triple.  So it has
a left inverse when this triangle map is a homotopy equivalence, as it is for a small move of the
upper circles.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_partOn_comp`: the composite.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_hasLeftInverse`: its left inverse.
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

/-- The part of a product with a chain over another one, between the generators over others. -/
theorem partOn_comp_levelMap_cornerSum {R A A' B B' C C' : Type*} [CommRing R] [Finite C']
    {L : Set ℤ} {ι : A → A'} {β : B → B'} {ν : C → C'} (hν : Injective ν)
    {c : A → B → C → ℤ → R} {c' : A' → B' → C' → ℤ → R} {θ : B × ↥(Iic (0 : ℤ)) →₀ R}
    (hs : IsSummable (cornerSum c' (chainsOn R (Iic 0) β θ)) L)
    (h : ∀ x y v n, c' (ι x) (β y) (ν v) n = c x y v n) :
    partOn R L hν ∘ₗ levelMap (cornerSum c' (chainsOn R (Iic 0) β θ)) L ∘ₗ chainsOn R L ι =
      levelMap (cornerSum c θ) L := by
  have : Finite C := Finite.of_injective ν hν
  have h' : ∀ x v n, cornerSum c' (chainsOn R (Iic 0) β θ) (ι x) (ν v) n = cornerSum c θ x v n :=
    fun x v _ => (Finsupp.sum_mapDomain_index (fun _ => zero_mul _)
      fun _ _ _ => add_mul _ _ _).trans
        (Finsupp.sum_congr fun q _ => congrArg (θ q * ·) (h x q.1 v _))
  have hs' : IsSummable (cornerSum c θ) L := fun x v i hi => by
    simpa only [h'] using hs (ι x) (ν v) i hi
  refine Finsupp.lhom_ext fun ⟨x, i⟩ r => Finsupp.ext fun ⟨v, j⟩ => ?_
  refine Eq.trans ?_ (levelMap_single_apply hs' x i r v j).symm
  rw [← h']
  refine Eq.trans ?_ (levelMap_single_apply hs (ι x) i r (ν v) j)
  have e : chainsOn R L ι (Finsupp.single (x, i) r) = Finsupp.single (ι x, i) r :=
    Finsupp.mapDomain_single
  rw [LinearMap.comp_apply, LinearMap.comp_apply, e]
  rfl

/-- The part of a chain on some of the generators is a chain map when no counts lead to these from
the others. -/
theorem isEquivariantChainMap_partOn {R A C : Type*} [CommRing R] [Finite A] {L : Set ℤ} {ν : C → A}
    (hν : Injective ν) {c : C → C → ℤ → R} {c' : A → A → ℤ → R} (hs : IsSummable c' L)
    (h : ∀ x y n, c' (ν x) (ν y) n = c x y n) (h0 : ∀ x ∉ range ν, ∀ y n, c' x (ν y) n = 0) :
    IsEquivariantChainMap (lowerLevel R A L) (levelDifferential c' L) (lowerLevel R C L)
      (levelDifferential c L) (partOn R L hν) := by
  refine (IsExtensionCount.isSplitExtension (c₀ := fun x y => c' x.1 y.1)
    (ι := ((↑) : {x // x ∉ range ν} → A)) ⟨⟨?_, fun x => ?_⟩, fun _ _ _ => rfl, h,
      fun x => h0 x x.2⟩ hs).projection
  · rintro (x | x) (y | y) e
    exacts [congrArg _ (Subtype.ext e), absurd ⟨y, e.symm⟩ x.2, absurd ⟨x, e⟩ y.2,
      congrArg _ (hν e)]
  · by_cases hx : x ∈ range ν
    exacts [⟨.inr hx.choose, hx.choose_spec⟩, ⟨.inl ⟨x, hx⟩, rfl⟩]

section Turned

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k} {Δ : MultiAnalyticData D}
  [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- The triangles of a regular family count for the families in the other cyclic order. -/
theorem isTriangleCount_turned_symm {f₁ f₂ f : Flavour} {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hR : Δ.IsRegularPath 3 l i H.ne.2.2.symm (J l i)) (hP : Δ.IsRegularPath 3 i j H.ne.1 (J i j))
    (hQ : Δ.IsRegularPath 3 l j H.ne.2.1.symm (J l j)) (hK : Δ.IsRegularFamily 3 J l i j K) :
    IsTriangleCount Δ 3 m
      (trianglePaths i l (J i j) (fun s => J l j (1 - s)) fun s => J l i (1 - s)) S₁ S₂ S₃
      fun x y v => triangles m K (swapGenerator v) x (swapGenerator y) := by
  obtain ⟨hij, hjl, hil⟩ := id H.ne
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁, J₁ = trianglePaths (D := D) i l (J i j) (fun s => J l j (1 - s))
    fun s => J l i (1 - s) := ⟨_, rfl⟩
  have e₁ : J₁ i j = J i j := hJ₁ ▸ trianglePaths_fst _ _ _ hjl
  have e₂ : J₁ j l = fun s => J l j (1 - s) := hJ₁ ▸ trianglePaths_snd _ _ _ hij
  have e₃ : J₁ i l = fun s => J l i (1 - s) := hJ₁ ▸ trianglePaths_top _ _ _
  have hset := H.isTriangleSetting (J := J₁) hp hp' (e₁ ▸ hP) (e₂ ▸ isRegularPath_reverse hQ)
    (e₃ ▸ isRegularPath_reverse hR)
  obtain ⟨t₁, t₂, t₃⟩ := turnPaths_turnPaths_turnPaths J₁ hij hjl hil
  have h₀ : IsTriangleCount Δ 3 m (turnPaths J₁ l) (swapGenerator ⁻¹' S₃) S₁
      (swapGenerator ⁻¹' S₂) (triangles m K) :=
    (isTriangleCount_triangles hil.symm hij hK).congr_paths
      (by simp only [turnPaths_self, e₃, sub_sub_cancel, trianglePaths_fst _ _ _ hij])
      (by simp only [turnPaths_of_ne _ hil, e₁, trianglePaths_snd _ _ _ hil.symm])
      (by simp only [turnPaths_self, e₂, sub_sub_cancel, trianglePaths_top])
  exact hJ₁ ▸ ((h₀.turn hset.turn hp hp').turn hset.turn.turn hp hp').congr_paths t₁.symm t₂.symm
    t₃.symm

end Turned

section Projection

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}
  {i j : Fin 3} {m : Fin D.k} {V : Set (D.Generator i j)} {J : D.PathOn}
  {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (H : HasCountsAbove hc hdis T m V J P) (hij : i ≠ j)
  {W : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j i)}
  (hW : AreAbove hc hdis T.isTorusSystem (swapSet V) W) {p : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))

omit H hij in
/-- Generators over different ones are different. -/
theorem AreAbove.injective_lift (hp : p ∈ range (T.circle j) ∩ range (T.circle i)) :
    Injective (hW.lift hp) := fun _ _ h => (hW.lift_inj hp hp h).1

include H hij in
/-- **The projection to the upper crossing** is a chain map for the families in the other order. -/
theorem HasCountsAbove.isEquivariantChainMap_projection
    (hpq : ∀ q ∈ range (T.circle i) ∩ range (T.circle j), 0 ≤ T.discIndex i j p q) {f : Flavour}
    (hs : IsSummable (restrictCoeff (discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
      fun s => P (1 - s)) W W) f.levels) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) W f.levels)
      (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f W
        fun s => P (1 - s))
      (lowerLevel (ZMod 2) (swapSet V) f.levels)
      (pathDifferential m f (swapSet V) fun s => J (1 - s))
      (partOn (ZMod 2) f.levels (hW.injective_lift hp.symm)) := by
  have := ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair j i hij.symm).finite_generator
  have key : ∀ (x y : swapSet V) (q : AngleTorus)
      (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) n,
      discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (fun s => P (1 - s))
        (hW.lift hq.symm x).1 (hW.lift hp.symm y).1 n =
      discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m P
        (overGenerator hc hdis T.isTorusSystem (swapGenerator y.1) hp)
        (overGenerator hc hdis T.isTorusSystem (swapGenerator x.1) hq) n := fun x y q hq n =>
    discs_reverse (D := modelMultiDiagram D c hc hdis T.isTorusSystem) hij P
      (overGenerator hc hdis T.isTorusSystem (swapGenerator y.1) hp)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x.1) hq) n
  refine isEquivariantChainMap_partOn _ hs (fun x y n => ?_) fun x hx y n => ?_
  · refine (key x y p hp n).trans ?_
    exact ((H _ y.2 _ x.2 p p hp hp (hpq p hp) n).1 rfl).trans (discs_reverse hij J _ _ n).symm
  · obtain ⟨x, q, hq, rfl⟩ := hW.exists_eq_lift x
    refine (key x y q hq.symm n).trans ?_
    refine (H _ y.2 _ x.2 p q hp hq.symm (hpq q hq.symm) n).2 ?_
    rintro rfl
    exact hx ⟨x, rfl⟩

end Projection

end FloerNaturality

namespace NeckTriangles

open FloerNaturality

variable {D : MultiDiagram 3} {Δ : MultiAnalyticData D} {J : Fin 3 → Fin 3 → D.PathOn}
  {K : D.FamilyOn} {V : ∀ i j, Set (D.Generator i j)} {T : MarkedCircles}
  {c : BoundaryCoordinates D.Surface 1} {S : TripleSetup Δ J K V T} {B : ℝ} {C : ℝ≥0}
  {O : Set (SymmetricProductSpace D.Surface D.d)} {ρ t : ℝ} {χ : AngleTorus → ℝ}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {β : ℂ → ℝ}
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
  {m : Fin D.k} (hVm : V 0 2 = torsionGenerators D m 0 2) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {θ : D.Generator 2 0 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve 2) (range ∘ D.curve 0) (D.w m) (fun s => J 0 2 (1 - s)) θ)
  {q : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2)) {f : Flavour}

include h hs hd hT hk hρ hN hN' hV hVm hθ

/-- **An added torus with an exchange of its upper circle** for a translate of the lower one: the
part of the map on the generators with the lower crossing is that of the triple. -/
theorem IsNeckTriple.eventually_partOn_comp
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (V 1 2) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 1)) S₃')
    (H : IsProductSetting D m f .minus f (V 1 2) (torsionGenerators D m 2 0) (swapSet (V 0 1)))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f S₁'
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0) S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 1 2 (by decide) P.2 →
      ∀ φ φ', IsUpperMap Δ m f H.ne.2.1 (J 1 2) (fun s => J 0 1 (1 - s)) φ →
        IsUpperMap Δ' m f H.ne.2.1 P.2 (fun s => P.1 (1 - s)) φ' →
        IsEquivariantChainMap (lowerLevel (ZMod 2) S₃' f.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃'
            fun s => P.1 (1 - s))
          (lowerLevel (ZMod 2) (swapSet (V 0 1)) f.levels)
          (pathDifferential m f (swapSet (V 0 1)) fun s => J 0 1 (1 - s))
          (partOn (ZMod 2) f.levels (h₃.injective_lift hT.crossing_mem.symm)) ∧
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 1 2) f.levels)
          (pathDifferential m f (V 1 2) (J 1 2)) (lowerLevel (ZMod 2) (swapSet (V 0 1)) f.levels)
          (pathDifferential m f (swapSet (V 0 1)) fun s => J 0 1 (1 - s))
          (partOn (ZMod 2) f.levels (h₃.injective_lift hT.crossing_mem.symm) ∘ₗ
            φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq)) φ := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  obtain ⟨r, hr, hr'⟩ := hT.exists_crossing h02
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1
    (h.eventually_exists_triangleLevelCount_eq hs hd hT.hasSimpleDiscs hT.hasRegularTriangles
      hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN hT.neg_one_le_discIndex hV)
  obtain ⟨A', hA', E', hE', hAE'⟩ := eventually_prod_iff.1 hE
  obtain ⟨P₂, hP₂, hP₂E, k₂⟩ := ((frequently_isRegularPath Δ' h02
    (h.path 0 2 (by decide))).and_eventually (hE'.and (hcount 0 2 (by decide)))).exists
  rw [hVm] at k₂
  obtain ⟨τ, hτ⟩ := hT.exists_isCrossingDegree_of_lt (i := 0) (j := 2) (by decide)
  obtain ⟨τ₀, hτ₀, hlow⟩ := hT.exists_isCrossingDegree
  have htop := k₂.isTopGenerator_reverse hT.hasOldDiscs hk (by decide) hτ hr hr' hθ
  have hS : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m 2 0)
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0) := fun x p hp =>
    (swapGenerator_mem_torsionGenerators_iff (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
      h02 (x := overGenerator hc hdis T.isTorusSystem (swapGenerator x) hp.symm)).trans
        ((areAbove_torsionGenerators hT.hasOldDiscs hk (by decide) hτ _ _ _).trans
          (swapGenerator_mem_torsionGenerators_iff m h02.symm))
  have hφ₀ : IsUpperMap Δ m f H.ne.2.1 (J 1 2) (fun s => J 0 1 (1 - s)) (levelMap (cornerSum
      (fun (x : V 1 2) (y : torsionGenerators D m 2 0) (v : swapSet (V 0 1)) =>
        triangles m K (swapGenerator v.1) x.1 (swapGenerator y.1)) (torsionPart m θ)) f.levels) :=
    ⟨fun s => J 0 2 (1 - s), θ, _, isRegularPath_reverse (S.regular_path 0 2 (by decide)), hθ,
      isTriangleCount_turned_symm H (S.regular_path 0 1 (by decide))
        (S.regular_path 1 2 (by decide)) (S.regular_path 0 2 (by decide)) S.regular_family, rfl⟩
  filter_upwards [(hA.prod_mk hA'), (hcount 0 1 (by decide)).prod_inl _,
    (hcount 1 2 (by decide)).prod_inr _] with P hP k₀ k₁ hP₀ hP₁ φ φ' hφ hφ'
  obtain ⟨L, hL, hKL⟩ := hAE hP.1 (hAE' hP.2 hP₂E) _ (holdsForGenericTriangleFamily_isRegularFamily
    (p := 3) (J := trianglePaths 0 2 P.1 P.2 P₂) h01 h12 h02 (by norm_num) ENNReal.ofNat_ne_top
      hP₀.path hP₁.path hP₂.path)
  have hcount' := isTriangleCount_turned_symm H' (J := trianglePaths 0 2 P.1 P.2 P₂) hP₀ hP₁ hP₂ hL
  have hφ₀' : IsUpperMap Δ' m f H.ne.2.1 P.2 (fun s => P.1 (1 - s)) (levelMap (cornerSum
      (fun (x : S₁') (y : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0)
        (v : S₃') => triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
          (swapGenerator v.1) x.1 (swapGenerator y.1))
      (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (chainsOn (ZMod 2) (Iic 0)
        (fun x => overGenerator hc hdis T.isTorusSystem x hr.symm) θ))) f.levels) :=
    ⟨fun s => P₂ (1 - s), _, _, isRegularPath_reverse hP₂, htop, hcount', rfl⟩
  have : Finite ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0) :=
    ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 1 0 h01.symm).finite_generator
  have hflavour := (hcount'.hasProductFlavour H').cornerSum (torsionPart
    (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (chainsOn (ZMod 2) (Iic 0)
      (fun x => overGenerator hc hdis T.isTorusSystem x hr.symm) θ))
  rw [torsionPart_chainsOn hS hr.symm (ofBlock_torsionPart h02.symm hθ)] at hφ₀' hflavour
  have e := partOn_comp_levelMap_cornerSum (h₃.injective_lift hT.crossing_mem.symm)
    (ι := h₁.lift hq) (c := fun (x : V 1 2) (y : torsionGenerators D m 2 0) (v : swapSet (V 0 1)) =>
        triangles m K (swapGenerator v.1) x.1 (swapGenerator y.1)) hflavour.isSummable
        fun x y v n => by
      obtain ⟨h₁, h₂⟩ := hT.triangles_eq hq hr
      refine (hKL (swapGenerator v.1) v.2 x.1 x.2 (swapGenerator y.1) (hVm ▸
        (swapGenerator_mem_torsionGenerators_iff m h02.symm).2 y.2) _ q r hT.crossing_mem hq hr h₂ m
          n).trans ?_
      rw [h₁, Nat.cast_one, mul_one]
  have hproj := k₀.isEquivariantChainMap_projection h01 h₃ hT.crossing_mem (fun s hs => by
    rw [hτ₀.discIndex_eq]
    by_cases hs' : s = AngleTorus.proj (-(π / 2 : ℝ))
    · rw [hs', sub_self]
    · have := (hlow s hs hs').1
      omega) (H'.top.hasFlavour_discs (by norm_num) ENNReal.ofNat_ne_top hk
        (isRegularPath_reverse hP₀)).isSummable
  have key := ((hφ'.areHomotopicAt H' hP₁ (isRegularPath_reverse hP₀) hφ₀').comp_right
    (k₁.isEquivariantChainMap h₁ hq (fun s hs => hT.crossing_eq h12 hs hq) (hT.discIndex_self 1 2 q)
      f)).comp_left hproj
  rw [e] at key
  exact ⟨hproj, key.trans (hφ₀.areHomotopicAt H (S.regular_path 1 2 (by decide))
    (isRegularPath_reverse (S.regular_path 0 1 (by decide))) hφ)⟩

/-- **An added torus with an exchange of its upper circle** has a left inverse when the change of
the upper circles of the triple is a homotopy equivalence. -/
theorem IsNeckTriple.eventually_hasLeftInverse
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 0)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (V 1 2) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 1)) S₃')
    (H : IsProductSetting D m f .minus f (V 1 2) (torsionGenerators D m 2 0) (swapSet (V 0 1)))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f S₁'
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 2 0) S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 0) (j := 1) (by decide) (J' 0 1) ×ˢ
        nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2),
      Δ'.IsRegularPath 3 0 1 (by decide) P.1 → Δ'.IsRegularPath 3 1 2 (by decide) P.2 →
      ∀ (φ : (V 1 2 × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (swapSet (V 0 1) × f.levels →₀ ZMod 2)) φ',
        IsUpperMap Δ m f H.ne.2.1 (J 1 2) (fun s => J 0 1 (1 - s)) φ →
        HasInverseAt m (J 1 2) (fun s => J 0 1 (1 - s)) φ →
        IsUpperMap Δ' m f H.ne.2.1 P.2 (fun s => P.1 (1 - s)) φ' →
        HasLeftInverse (lowerLevel (ZMod 2) (V 1 2) f.levels)
          (pathDifferential m f (V 1 2) (J 1 2)) (lowerLevel (ZMod 2) S₃' f.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃'
            fun s => P.1 (1 - s)) (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hq)) := by
  filter_upwards [h.eventually_partOn_comp hs hd hT hk hρ hN hN' hV hVm hθ hq h₁ h₃ H H'] with P hP
    hP₀ hP₁ φ φ' hφ hinv hφ'
  obtain ⟨hπ, hcomp⟩ := hP hP₀ hP₁ φ φ' hφ hφ'
  exact HasLeftInverse.of_comp hπ hinv hcomp

end NeckTriangles

end FurtherProofs

end
