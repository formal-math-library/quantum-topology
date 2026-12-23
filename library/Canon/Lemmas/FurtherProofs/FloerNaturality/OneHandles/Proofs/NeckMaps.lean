/-
Triangle maps with a top generator in a corner, near a long neck.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Equivalences.Proofs.LowerTranslates
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckTop
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Families
import Canon.Lemmas.FurtherProofs.NeckTriangles.Count.Proofs.ThinTriples

/-!
# Triangle maps near a long neck

On a long neck every generator of a pair has one generator above it, when the circles of the torus
cross once.  This inclusion of the complex of the pair in that of the stabilised one is a chain map.
It commutes with the changes of the lower or upper circles, up to homotopy, when the new circles of
the torus are a thin pair and a third circle.

## Main results

* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_exists_isRegularFamily`: regular families
  with the triangles of the triple.
* `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_lower_comp`,
  `FurtherProofs.NeckTriangles.IsNeckTriple.eventually_upper_comp`: the maps of changes of circles
  commute with the inclusion.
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

section Levels

variable {R A A' B B' C C' : Type*} [CommRing R] {L : Set ℤ} {ι : A → A'} {κ : C → C'}
  (hκ : Bijective κ)

include hκ

/-- The image of a chain over another one, under a map with the coefficients of another map. -/
theorem levelMap_chainsOn {c : A → C → ℤ → R} {c' : A' → C' → ℤ → R} {t : A × L →₀ R}
    (h : ∀ x ∈ t.support, ∀ v n, c' (ι x.1) (κ v) n = c x.1 v n) :
    levelMap c' L (chainsOn R L ι t) = chainsOn R L κ (levelMap c L t) := by
  simp only [levelMap, Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply]
  refine (Finsupp.sum_congr fun x hx => ?_).trans (map_finsuppSum (chainsOn R L κ) t _).symm
  rw [map_smul]
  refine congrArg (t x • ·) (Eq.trans (finsum_eq_of_bijective (Prod.map κ id)
    (hκ.prodMap bijective_id) fun p => ?_).symm
    ((chainsOn R L κ).toAddMonoidHom.map_finsum_of_injective
      (Finsupp.mapDomain_injective (hκ.1.prodMap injective_id)) _).symm)
  simp [h x hx]

/-- Maps with the coefficients of other ones on the generators over some. -/
theorem levelMap_comp_chainsOn {c : A → C → ℤ → R} {c' : A' → C' → ℤ → R}
    (h : ∀ x v n, c' (ι x) (κ v) n = c x v n) :
    levelMap c' L ∘ₗ chainsOn R L ι = chainsOn R L κ ∘ₗ levelMap c L :=
  LinearMap.ext fun _ => levelMap_chainsOn hκ fun x _ => h x.1

/-- The product of two chains over others, with the coefficients of another product. -/
theorem levelMap_cornerSum_chainsOn {c : A → B → C → ℤ → R} {c' : A' → B' → C' → ℤ → R}
    {β : B → B'} {t : A × L →₀ R} {u : B × ↥(Iic (0 : ℤ)) →₀ R}
    (h : ∀ x ∈ t.support, ∀ y ∈ u.support, ∀ v n, c' (ι x.1) (β y.1) (κ v) n = c x.1 y.1 v n) :
    levelMap (cornerSum c' (chainsOn R (Iic 0) β u)) L (chainsOn R L ι t) =
      chainsOn R L κ (levelMap (cornerSum c u) L t) :=
  levelMap_chainsOn hκ fun x hx v _ =>
    (Finsupp.sum_mapDomain_index (fun _ => zero_mul _) fun _ _ _ => add_mul _ _ _).trans
      (Finsupp.sum_congr fun q hq => congrArg (u q * ·) (h x hx q hq v _))

end Levels

section Reversed

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k}

/-- The discs of a reversed path. -/
theorem discs_reverse (hij : i ≠ j) (P : D.PathOn) (x y : D.Generator i j) (n : ℤ) :
    discs m (fun s => P (1 - s)) (swapGenerator y) (swapGenerator x) n = discs m P x y n :=
  if_congr Iff.rfl rfl (Duality.diskCount_reverse
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) fun φ =>
      and_congr (forall_congr' fun μ => imp_congr (Duality.hasClassMaslovIndex_classEquiv_iff
        (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve i)
        (D.isCurveFamily_curve j) (D.transverse i j hij) φ μ) Iff.rfl) (forall_congr' fun k =>
          iff_congr (Duality.hasClassMultiplicity_classEquiv_iff φ k) Iff.rfl))

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- Regular paths are dense among the paths of the data. -/
theorem frequently_isRegularPath (Δ : MultiAnalyticData D) (hij : i ≠ j) {P : D.PathOn}
    (hP : (Δ.pairData i j hij).IsPath P) :
    ∃ᶠ Q in nearPaths Δ hij P, Δ.IsRegularPath 3 i j hij Q := by
  refine fun h => ?_
  obtain ⟨U, hU, hUP⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 h
  obtain ⟨Q, hQU, hQ, hreg⟩ := (Δ.pairData i j hij).exists_generic_near
    (Δ.holdsForGenericPath_isRegularPath (p := 3) (by norm_num) ENNReal.ofNat_ne_top hij) hP hU
  exact hUP ⟨hQU, hQ⟩ hreg

/-- **The triangles of a regular family in the cyclic order**, with the reversed paths at two of the
vertices. -/
theorem isTriangleCount_turned {f₁ f₂ f : Flavour} {S₁ : Set (D.Generator i j)}
    {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hQ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (hR : Δ.IsRegularPath 3 l i H.ne.2.2.symm (J l i))
    (hP : Δ.IsRegularPath 3 j i H.ne.1.symm (J j i)) (hK : Δ.IsRegularFamily 3 J j l i K) :
    IsTriangleCount Δ 3 m
      (trianglePaths i l (fun s => J j i (1 - s)) (J j l) fun s => J l i (1 - s)) S₁ S₂ S₃
      fun x y v => triangles m K y (swapGenerator v) (swapGenerator x) := by
  obtain ⟨hij, hjl, hil⟩ := id H.ne
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨J₁, hJ₁⟩ : ∃ J₁, J₁ = trianglePaths (D := D) i l (fun s => J j i (1 - s)) (J j l)
    fun s => J l i (1 - s) := ⟨_, rfl⟩
  have e₁ : J₁ i j = fun s => J j i (1 - s) := hJ₁ ▸ trianglePaths_fst _ _ _ hjl
  have e₂ : J₁ j l = J j l := hJ₁ ▸ trianglePaths_snd _ _ _ hij
  have e₃ : J₁ i l = fun s => J l i (1 - s) := hJ₁ ▸ trianglePaths_top _ _ _
  have hset := H.isTriangleSetting (J := J₁) hp hp' (e₁ ▸ isRegularPath_reverse hP) (e₂ ▸ hQ)
    (e₃ ▸ isRegularPath_reverse hR)
  obtain ⟨t₁, t₂, t₃⟩ := turnPaths_turnPaths_turnPaths J₁ hij hjl hil
  have h₀ : IsTriangleCount Δ 3 m (turnPaths (turnPaths J₁ l) j) S₂ (swapGenerator ⁻¹' S₃)
      (swapGenerator ⁻¹' S₁) (triangles m K) :=
    (isTriangleCount_triangles hjl hil.symm hK).congr_paths
      (by simp only [turnPaths_self, e₂, sub_sub_cancel, trianglePaths_fst _ _ _ hil.symm])
      (by simp only [turnPaths_of_ne _ hjl.symm, turnPaths_self, e₃, sub_sub_cancel,
        trianglePaths_snd _ _ _ hjl])
      (by simp only [turnPaths_self, turnPaths_of_ne _ hil, e₁, sub_sub_cancel, trianglePaths_top])
  exact hJ₁ ▸ (h₀.turn hset.turn.turn hp hp').congr_paths t₁.symm t₂.symm t₃.symm

/-- A regular family with a top generator at the first vertex gives a change of the upper circles,
with the reversed paths at the other vertices. -/
theorem isUpperMap_turned {f : Flavour} {S₁ : Set (D.Generator i j)} {S₃ : Set (D.Generator i l)}
    (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l) S₃)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hQ : Δ.IsRegularPath 3 j l H.ne.2.1 (J j l))
    (hR : Δ.IsRegularPath 3 l i H.ne.2.2.symm (J l i))
    (hP : Δ.IsRegularPath 3 j i H.ne.1.symm (J j i)) (hK : Δ.IsRegularFamily 3 J j l i K)
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (J j l) θ) :
    IsUpperMap Δ m f H.ne.2.1 (fun s => J j i (1 - s)) (fun s => J l i (1 - s))
      (levelMap (cornerSum (fun (x : S₁) (y : torsionGenerators D m j l) (v : S₃) =>
        triangles m K y.1 (swapGenerator v.1) (swapGenerator x.1)) (torsionPart m θ))
          f.levels) :=
  ⟨J j l, θ, _, hQ, hθ, isTriangleCount_turned H hQ hR hP hK, rfl⟩

end Reversed

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}
  {i j : Fin 3} {m : Fin D.k}

section Lift

variable {V : Set (D.Generator i j)}
  {V' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator i j)}
  (hV : AreAbove hc hdis T.isTorusSystem V V') {p : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p)
  {J : D.PathOn} {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}
  (H : HasCountsAbove hc hdis T m V J P) (hpp : T.discIndex i j p p = 0) (f : Flavour)

include hall H hpp

/-- **The inclusion of a pair** in a stabilised one is a chain map near a long neck. -/
theorem HasCountsAbove.isEquivariantChainMap :
    IsEquivariantChainMap (lowerLevel (ZMod 2) V f.levels) (pathDifferential m f V J)
      (lowerLevel (ZMod 2) V' f.levels)
      (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f V' P)
      (chainsOn (ZMod 2) f.levels (hV.lift hp)) :=
  ⟨(lowerLevel_comp_chainsOn _).symm, (levelMap_comp_chainsOn (hV.bijective_lift hp hall)
    fun x y n => (H x.1 x.2 y.1 y.2 p p hp hp hpp.ge n).1 rfl).symm⟩

/-- So it is for the families in the other order and the reversed paths. -/
theorem HasCountsAbove.isEquivariantChainMap_reverse (hij : i ≠ j)
    {W' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j i)}
    (hW : AreAbove hc hdis T.isTorusSystem (swapSet V) W') :
    IsEquivariantChainMap (lowerLevel (ZMod 2) (swapSet V) f.levels)
      (pathDifferential m f (swapSet V) fun s => J (1 - s)) (lowerLevel (ZMod 2) W' f.levels)
      (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f W'
        fun s => P (1 - s))
      (chainsOn (ZMod 2) f.levels (hW.lift hp.symm)) :=
  ⟨(lowerLevel_comp_chainsOn _).symm, (levelMap_comp_chainsOn (hW.bijective_lift hp.symm
    fun r hr => hall r hr.symm) fun x y n => (discs_reverse (D := modelMultiDiagram D c hc hdis
      T.isTorusSystem) hij P (overGenerator hc hdis T.isTorusSystem (swapGenerator y.1) hp)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x.1) hp) n).trans
        (((H _ y.2 _ x.2 p p hp hp hpp.ge n).1 rfl).trans (discs_reverse hij J _ _ n).symm)).symm⟩

end Lift

section Torsion

variable (hS : AreAbove hc hdis T.isTorusSystem (torsionGenerators D m i j)
    (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j)) {p : AngleTorus}
  (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
  {θ : D.Generator i j × ↥(Iic (0 : ℤ)) →₀ ZMod 2} (hθ : ofBlock _ _ (torsionPart m θ) = θ)

include hθ

/-- The torsion part of a chain over one of torsion generators. -/
theorem torsionPart_chainsOn :
    torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (chainsOn (ZMod 2) (Iic 0)
        (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ) =
      chainsOn (ZMod 2) (Iic 0) (hS.lift hp) (torsionPart m θ) := by
  refine Eq.trans (congrArg _ ?_) (toBlock_ofBlock _ _)
  conv_lhs => rw [← hθ]
  show Finsupp.mapDomain _ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
  rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  rfl

/-- Products with a chain over one of torsion generators, with the coefficients of the product with
that chain. -/
theorem levelMap_cornerSum_torsionPart {A A' C C' : Type*} {ι : A → A'} {κ : C → C'}
    (hκ : Bijective κ) {a : A → torsionGenerators D m i j → C → ℤ → ZMod 2}
    {a' : A' → torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m i j → C' → ℤ →
      ZMod 2} (h : ∀ y x v n, a' (ι y) (hS.lift hp x) (κ v) n = a y x v n) (L : Set ℤ) :
    levelMap (cornerSum a' (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
        (chainsOn (ZMod 2) (Iic 0) (fun x => overGenerator hc hdis T.isTorusSystem x hp) θ))) L ∘ₗ
          chainsOn (ZMod 2) L ι =
      chainsOn (ZMod 2) L κ ∘ₗ levelMap (cornerSum a (torsionPart m θ)) L := by
  rw [torsionPart_chainsOn hS hp hθ]
  exact LinearMap.ext fun _ => levelMap_cornerSum_chainsOn hκ fun y _ x _ => h y.1 x.1

end Torsion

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
  {m : Fin D.k} (hVm : V 0 1 = torsionGenerators D m 0 1) [Fact (1 ≤ (3 : ℝ≥0∞))]
  {θ : D.Generator 0 1 × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
  (hθ : IsTopGenerator (range ∘ D.curve 0) (range ∘ D.curve 1) (D.w m) (J 0 1) θ)
  {q r : AngleTorus} (hq : q ∈ range (T.circle 1) ∩ range (T.circle 2))
  (hr : r ∈ range (T.circle 0) ∩ range (T.circle 2))

include h hs hd hT hk hρ hN hN' hV hVm hθ

/-- **Regular families near a long neck**: for regular paths near those of the neck there are a
regular path at the first vertex, with the top generator over a given one, and a family with the
triangles of the triple. -/
theorem IsNeckTriple.eventually_exists_isRegularFamily
    (hset : IsDiscSetting ((modelMultiDiagram D c hc hdis T.isTorusSystem).pair 0 1 (by decide))
      .minus (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1)) :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∃ P₀ L, Δ'.IsRegularPath 3 0 1 (by decide) P₀ ∧
        IsTopGenerator (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 0)
          (range ∘ (modelMultiDiagram D c hc hdis T.isTorusSystem).curve 1)
          ((modelMultiDiagram D c hc hdis T.isTorusSystem).w m) P₀ (chainsOn (ZMod 2) (Iic 0)
            (fun x => overGenerator hc hdis T.isTorusSystem x hT.crossing_mem) θ) ∧
        Δ'.IsRegularFamily 3 (trianglePaths 0 2 P₀ P.1 P.2) 0 1 2 L ∧
        ∀ x ∈ torsionGenerators D m 0 1, ∀ y ∈ V 1 2, ∀ v ∈ V 0 2, ∀ n,
          triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L
            (overGenerator hc hdis T.isTorusSystem x hT.crossing_mem)
            (overGenerator hc hdis T.isTorusSystem y hq)
            (overGenerator hc hdis T.isTorusSystem v hr) n = triangles m K x y v n := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨τ, hτ, hlow⟩ := hT.exists_isCrossingDegree
  obtain ⟨hcard, hpqr⟩ := hT.triangles_eq hq hr
  have h₁ := h.eventually_exists_triangleLevelCount_eq hs hd hT.hasSimpleDiscs
    hT.hasRegularTriangles hT.range_circle_subset hT.hasOldTriangles hT.hasOldDiscs hk hρ hN
    hT.neg_one_le_discIndex hV
  have h₂ := eventually_hasCountsAbove (i := 0) (j := 1) h hd hT.hasSimpleDiscs hT.hasOldDiscs hk
    hρ.le (by decide) hN' (hT.neg_one_le_discIndex 0 1) (hV 0 1 (by decide)) m
  obtain ⟨A, hA, E, hE, hAE⟩ := eventually_prod_iff.1 h₁
  obtain ⟨P₀, hP₀, hP₀A, hP₀c⟩ := ((frequently_isRegularPath Δ' h01
    (h.path 0 1 (by decide))).and_eventually (hA.and h₂)).exists
  filter_upwards [hE] with P hP hP₁ hP₂
  obtain ⟨L, hL, hcount⟩ := hAE hP₀A hP _ (holdsForGenericTriangleFamily_isRegularFamily (p := 3)
    (J := trianglePaths 0 2 P₀ P.1 P.2) h01 (by decide) (by decide) (by norm_num)
    ENNReal.ofNat_ne_top hP₀.path hP₁.path hP₂.path)
  refine ⟨P₀, L, hP₀, ?_, hL, fun x hx y hy v hv n => ?_⟩
  · rw [hVm] at hP₀c
    exact hP₀c.isTopGenerator hT.hasOldDiscs hk (by decide) hτ hset hP₀ hT.crossing_mem hlow hθ
  · refine (hcount x (hVm ▸ hx) y hy v hv _ q r hT.crossing_mem hq hr hpqr m n).trans ?_
    rw [hcard, Nat.cast_one, mul_one]

variable {f : Flavour}

/-- **Changes of the lower circles commute with the inclusion** near a long neck. -/
theorem IsNeckTriple.eventually_lower_comp
    {S₂' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 1 2)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 0 2)}
    (h₂ : AreAbove hc hdis T.isTorusSystem (V 1 2) S₂')
    (h₃ : AreAbove hc hdis T.isTorusSystem (V 0 2) S₃')
    (H : IsProductSetting D m .minus f f (torsionGenerators D m 0 1) (V 1 2) (V 0 2))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m .minus f f
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) S₂' S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ φ φ', IsLowerMap Δ m f H.ne.1 (J 1 2) (J 0 2) φ → IsLowerMap Δ' m f H.ne.1 P.1 P.2 φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (V 1 2) f.levels)
          (pathDifferential m f (V 1 2) (J 1 2)) (lowerLevel (ZMod 2) S₃' f.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃' P.2)
          (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₂.lift hq))
          (chainsOn (ZMod 2) f.levels (h₃.lift hr) ∘ₗ φ) := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  filter_upwards [h.eventually_exists_isRegularFamily hs hd hT hk hρ hN hN' hV hVm hθ hq hr H'.fst,
    (hcount 1 2 (by decide)).prod_inl _, (hcount 0 2 (by decide)).prod_inr _]
    with P hP k₂ k₃ hP₁ hP₂ φ φ' hφ hφ'
  obtain ⟨P₀, L, hP₀, hθ', hL, hcount⟩ := hP hP₁ hP₂
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) hT.exists_isCrossingDegree.choose_spec.1
  have hφ₀ : IsLowerMap Δ m f h01 (J 1 2) (J 0 2) (levelMap (cornerSum
      (fun (y : V 1 2) (x : torsionGenerators D m 0 1) (v : V 0 2) => triangles m K x.1 y.1 v.1)
      (torsionPart m θ)) f.levels) :=
    ⟨J 0 1, θ, _, S.regular_path 0 1 (by decide), hθ,
      isTriangleCount_triangles h01 h12 S.regular_family, rfl⟩
  have hφ₀' : IsLowerMap Δ' m f h01 P.1 P.2 (levelMap (cornerSum
      (fun (y : S₂') (x : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1)
        (v : S₃') => triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1 y.1 v.1)
      (torsionPart (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m (chainsOn (ZMod 2) (Iic 0)
        (fun x => overGenerator hc hdis T.isTorusSystem x hT.crossing_mem) θ))) f.levels) :=
    ⟨P₀, _, _, hP₀, hθ', isTriangleCount_triangles h01 h12 hL, rfl⟩
  have e := levelMap_cornerSum_torsionPart hS hT.crossing_mem (ofBlock_torsionPart h01 hθ)
    (h₃.bijective_lift hr fun s hs => hT.crossing_eq h02 hs hr) (ι := h₂.lift hq)
    (a := fun (y : V 1 2) (x : torsionGenerators D m 0 1) (v : V 0 2) =>
      triangles m K x.1 y.1 v.1) (a' := fun (y : S₂')
        (x : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) (v : S₃') =>
      triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1 y.1 v.1)
    (fun y x v n => hcount x.1 x.2 y.1 y.2 v.1 v.2 n) f.levels
  exact ((hφ'.areHomotopicAt H' hP₁ hP₂ hφ₀').comp_right (k₂.isEquivariantChainMap h₂ hq
    (fun s hs => hT.crossing_eq h12 hs hq) (hT.discIndex_self 1 2 q) f)).trans (e ▸
      (hφ₀.areHomotopicAt H (S.regular_path 1 2 (by decide)) (S.regular_path 0 2 (by decide))
        hφ).comp_left (k₃.isEquivariantChainMap h₃ hr (fun s hs => hT.crossing_eq h02 hs hr)
          (hT.discIndex_self 0 2 r) f))

/-- **Changes of the upper circles commute with the inclusion** near a long neck. -/
theorem IsNeckTriple.eventually_upper_comp
    {S₁' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 0)}
    {S₃' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator 2 1)}
    (h₁ : AreAbove hc hdis T.isTorusSystem (swapSet (V 0 2)) S₁')
    (h₃ : AreAbove hc hdis T.isTorusSystem (swapSet (V 1 2)) S₃')
    (H : IsProductSetting D m f .minus f (swapSet (V 0 2)) (torsionGenerators D m 0 1)
      (swapSet (V 1 2)))
    (H' : IsProductSetting (modelMultiDiagram D c hc hdis T.isTorusSystem) m f .minus f S₁'
      (torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) S₃') :
    ∀ᶠ P in nearPaths Δ' (i := 1) (j := 2) (by decide) (J' 1 2) ×ˢ
        nearPaths Δ' (i := 0) (j := 2) (by decide) (J' 0 2),
      Δ'.IsRegularPath 3 1 2 (by decide) P.1 → Δ'.IsRegularPath 3 0 2 (by decide) P.2 →
      ∀ φ φ', IsUpperMap Δ m f H.ne.2.1 (fun s => J 0 2 (1 - s)) (fun s => J 1 2 (1 - s)) φ →
        IsUpperMap Δ' m f H.ne.2.1 (fun s => P.2 (1 - s)) (fun s => P.1 (1 - s)) φ' →
        AreEquivariantlyHomotopic (lowerLevel (ZMod 2) (swapSet (V 0 2)) f.levels)
          (pathDifferential m f (swapSet (V 0 2)) fun s => J 0 2 (1 - s))
          (lowerLevel (ZMod 2) S₃' f.levels)
          (pathDifferential (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m f S₃'
            fun s => P.1 (1 - s))
          (φ' ∘ₗ chainsOn (ZMod 2) f.levels (h₁.lift hr.symm))
          (chainsOn (ZMod 2) f.levels (h₃.lift hq.symm) ∘ₗ φ) := by
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have hcount := fun i j (hij : i < j) => eventually_hasCountsAbove h hd hT.hasSimpleDiscs
    hT.hasOldDiscs hk hρ.le hij hN' (hT.neg_one_le_discIndex i j) (hV i j hij) m
  filter_upwards [h.eventually_exists_isRegularFamily hs hd hT hk hρ hN hN' hV hVm hθ hq hr H'.snd,
    (hcount 1 2 (by decide)).prod_inl _, (hcount 0 2 (by decide)).prod_inr _]
    with P hP k₂ k₃ hP₁ hP₂ φ φ' hφ hφ'
  obtain ⟨P₀, L, hP₀, hθ', hL, hcount⟩ := hP hP₁ hP₂
  have hS := areAbove_torsionGenerators (hc := hc) (hdis := hdis) (m := m) hT.hasOldDiscs hk
    (by decide) hT.exists_isCrossingDegree.choose_spec.1
  have hφ₀ := isUpperMap_turned H (S.regular_path 0 1 (by decide)) (S.regular_path 1 2 (by decide))
    (S.regular_path 0 2 (by decide)) S.regular_family hθ
  have hφ₀' := isUpperMap_turned H' (J := trianglePaths 0 2 P₀ P.1 P.2) hP₀ hP₁ hP₂ hL hθ'
  have e := levelMap_cornerSum_torsionPart hS hT.crossing_mem (ofBlock_torsionPart H.ne.2.1 hθ)
    (h₃.bijective_lift hq.symm fun s hs => hT.crossing_eq h12 hs.symm hq) (ι := h₁.lift hr.symm)
    (a := fun (y : swapSet (V 0 2)) (x : torsionGenerators D m 0 1) (v : swapSet (V 1 2)) =>
      triangles m K x.1 (swapGenerator v.1) (swapGenerator y.1)) (a' := fun (y : S₁')
        (x : torsionGenerators (modelMultiDiagram D c hc hdis T.isTorusSystem) m 0 1) (v : S₃') =>
      triangles (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m L x.1
        (swapGenerator v.1) (swapGenerator y.1))
    (fun y x v n => hcount x.1 x.2 _ v.2 _ y.2 n) f.levels
  exact ((hφ'.areHomotopicAt H' (isRegularPath_reverse hP₂) (isRegularPath_reverse hP₁)
    hφ₀').comp_right (k₃.isEquivariantChainMap_reverse hr (fun s hs => hT.crossing_eq h02 hs hr)
      (hT.discIndex_self 0 2 r) f h02 h₁)).trans (e ▸ (hφ₀.areHomotopicAt H
        (isRegularPath_reverse (S.regular_path 0 2 (by decide)))
        (isRegularPath_reverse (S.regular_path 1 2 (by decide))) hφ).comp_left
          (k₂.isEquivariantChainMap_reverse hq (fun s hs => hT.crossing_eq h12 hs hq)
            (hT.discIndex_self 1 2 q) f h12 h₃))

end NeckTriangles

end FurtherProofs

end
