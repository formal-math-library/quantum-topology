/-
Counts of discs and triangles for families in another order.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneHandles.Proofs.NeckMaps
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.LoopActions
import Canon.Lemmas.FurtherProofs.NeckTriangles.Loops.Proofs.LoopValues

/-!
# Families in another order

The triangles of a triple of families are those of the triple in each cyclic order, with the paths
of two pairs reversed.  Reversed paths have the same discs, in the other direction, so the actions
of loops agree as well.  Near a long neck the complex of two families whose circles on the torus
cross twice has two parts, and in the other order these change their roles.

## Main results

* `FurtherProofs.FloerNaturality.IsProductSetting.turn`: the setting of the triangles.
* `FurtherProofs.FloerNaturality.isUpperMap_turned_twice`: the map of a change of circles given by
  the triangles in the other cyclic order.
* `FurtherProofs.FloerNaturality.loopDiscs_reverse`: the action of a loop.
* `FurtherProofs.FloerNaturality.HasCountsAbove.isExtensionCount_reverse`: the two parts of the
  complex near a long neck.
-/

open Set Function Metric Filter HeegaardFloer FloerAnalysis FloerAnalysis.Stab
open FloerAnalysis.FlavourLevels FurtherTheory.FloerNaturality FurtherTheory.RibbonMaps
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open FloerTheory.TriangleEdges (cornerSum)
open scoped NNReal ENNReal Real Manifold

noncomputable section

namespace FurtherProofs.FloerNaturality

open NeckTriangles

section Turn

variable {N : ℕ} {D : MultiDiagram N} {i j l : Fin N} {m : Fin D.k} {f₁ f₂ f : Flavour}
  {S₁ : Set (D.Generator i j)} {S₂ : Set (D.Generator j l)} {S₃ : Set (D.Generator i l)}

/-- Antichains for a triple are some for the triple in the cyclic order. -/
theorem IsProductSetting.turn (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    (hf : (-1 : ℤ) ∈ f₂.levels → (-1 : ℤ) ∈ f.levels) :
    IsProductSetting D m f f₁ f₂ (swapSet S₃) S₁ (swapSet S₂) where
  ne := ⟨H.ne.2.2.symm, H.ne.1, H.ne.2.1.symm⟩
  one := H.one
  fst := H.top.swap
  snd := H.fst
  top := H.snd.swap
  triangles v hv x hx y hy :=
    hasTriangleAntichain_turn H.ne.1 H.ne.2.1 H.ne.2.2 (H.triangles x hx _ hy _ hv)
  finite h μ v hv x hx y hy := by
    refine (H.finite (hf h) μ x hx _ hy _ hv).subset ?_
    rintro n ⟨φ, hμ, hn, h0⟩
    obtain ⟨ψ, rfl⟩ := bijective_rotateClass.2 φ
    exact ⟨ψ, (isTriangleIndex_rotateClass_iff (D.isCurveFamily_curve i) (D.isCurveFamily_curve j)
      (D.isCurveFamily_curve l) (D.transverse i j H.ne.1) (D.transverse i l H.ne.2.2)
      (D.transverse j l H.ne.2.1)).1 hμ, isTriangleMultiplicity_rotateClass_iff.1 hn,
      fun q hq k hk => h0 q hq k (isTriangleMultiplicity_rotateClass_iff.2 hk)⟩

variable {Δ : MultiAnalyticData D} [Fact (1 ≤ (3 : ℝ≥0∞))]

/-- **The triangles of a regular family in the other cyclic order.** -/
theorem isTriangleCount_turned_twice (H : IsProductSetting D m f₁ f₂ f S₁ S₂ S₃)
    {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn} (hP : Δ.IsRegularPath 3 i j H.ne.1 (J i j))
    (hQ : Δ.IsRegularPath 3 l j H.ne.2.1.symm (J l j))
    (hR : Δ.IsRegularPath 3 l i H.ne.2.2.symm (J l i)) (hK : Δ.IsRegularFamily 3 J l i j K) :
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

/-- A regular family with a top generator at the last vertex gives a change of the upper circles,
with the reversed paths at two of the vertices. -/
theorem isUpperMap_turned_twice (H : IsProductSetting D m f .minus f S₁ (torsionGenerators D m j l)
    S₃) {J : Fin N → Fin N → D.PathOn} {K : D.FamilyOn}
    (hP : Δ.IsRegularPath 3 i j H.ne.1 (J i j))
    (hQ : Δ.IsRegularPath 3 l j H.ne.2.1.symm (J l j))
    (hR : Δ.IsRegularPath 3 l i H.ne.2.2.symm (J l i)) (hK : Δ.IsRegularFamily 3 J l i j K)
    {θ : D.Generator j l × ↥(Iic (0 : ℤ)) →₀ ZMod 2}
    (hθ : IsTopGenerator (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) (fun s => J l j (1 - s))
      θ) :
    IsUpperMap Δ m f H.ne.2.1 (J i j) (fun s => J l i (1 - s))
      (levelMap (cornerSum (fun (x : S₁) (y : torsionGenerators D m j l) (v : S₃) =>
        triangles m K (swapGenerator v.1) x.1 (swapGenerator y.1)) (torsionPart m θ)) f.levels) :=
  ⟨_, θ, _, isRegularPath_reverse hQ, hθ, isTriangleCount_turned_twice H hP hQ hR hK, rfl⟩

end Turn

section Loops

variable {D : MultiDiagram 3} {i j : Fin 3}

/-- The discs of a reversed path are those of the path, turned round. -/
theorem exists_discs_reverse (hij : i ≠ j) (P : D.PathOn) (x y : D.Generator i j) :
    ∃ e : Degeneration.Disc (D.curve i) (D.curve j) P x y ≃ Degeneration.Disc (D.curve j)
        (D.curve i) (fun s => P (1 - s)) (swapGenerator y) (swapGenerator x),
      ∀ t, (e t).1.1 = Duality.classEquiv t.1.1 := by
  have hμ := fun (φ : D.DiscClass x y) => Duality.hasClassMaslovIndex_classEquiv_iff
    (fun p p' => SymmetricProductSpace.mk_eq_mk_iff p p') (D.isCurveFamily_curve i)
    (D.isCurveFamily_curve j) (D.transverse i j hij) φ 1
  have hm := fun (φ : D.DiscClass x y) =>
    Duality.unparametrizedModuli_reverse 𝓘(ℝ, Fin D.d → ℂ) (J := P) (φ := φ)
  let e : Degeneration.Disc (D.curve i) (D.curve j) P x y → Degeneration.Disc (D.curve j)
      (D.curve i) (fun s => P (1 - s)) (swapGenerator y) (swapGenerator x) := fun t =>
    ⟨⟨Duality.classEquiv t.1.1, (hμ t.1.1).2 t.1.2⟩,
      ⟨(fun O => Duality.halfTurn '' O) t.2.1, (hm t.1.1).ge (mem_image_of_mem _ t.2.2)⟩⟩
  have hinj : Injective fun O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d) =>
      Duality.halfTurn '' O :=
    image_injective.2 (LeftInverse.injective Duality.halfTurn_halfTurn)
  refine ⟨.ofBijective e ⟨fun t t' h => disc_ext (hinj ?_), ?_⟩, fun t => rfl⟩
  · exact congrArg (fun s => s.2.1) h
  · rintro ⟨⟨φ, hφ⟩, O, hO⟩
    obtain ⟨φ, rfl⟩ := Duality.classEquiv.surjective φ
    obtain ⟨O', hO', rfl⟩ := (hm φ).le hO
    exact ⟨⟨⟨φ, (hμ φ).1 hφ⟩, O', hO'⟩, disc_ext rfl⟩

/-- **The action of a loop for a reversed path.** -/
theorem loopDiscs_reverse {ι : Type*} [Fintype ι] (hij : i ≠ j) (P : D.PathOn)
    (x y : D.Generator i j) {z : D.Surface} {p : ι → D.Surface} (n : ℤ) :
    loopDiscs (D.curve j) (D.curve i) z p (fun s => P (1 - s)) (swapGenerator y) (swapGenerator x)
      n = loopDiscs (D.curve i) (D.curve j) z p P x y n := by
  obtain ⟨e, he⟩ := exists_discs_reverse hij P x y
  have key : ∀ q t, IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) q t.1.1 =
      IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve i) q (e t).1.1 := fun q t => by
    rw [he]
    exact funext fun k => propext (Duality.hasClassMultiplicity_classEquiv_iff t.1.1 k).symm
  refine Finset.sum_congr rfl fun k _ => ((finsum_congr fun t => ?_).trans
    (finsum_comp_equiv (e.subtypeEquiv fun t => iff_of_eq (congrFun (key z t) n)))).symm
  exact congrArg valueModTwo (key (p k) t.1)

/-- Points pair off in the regions of two families in each order. -/
theorem PairOff.symm {ι : Type*} {q : ι → D.Surface} (h : PairOff D i j q) : PairOff D j i q := by
  obtain ⟨σ, h₁, h₂, h₃⟩ := h
  refine ⟨σ, h₁, h₂, fun c => ?_⟩
  rw [offCurves, union_comm]
  exact h₃ c

end Loops

section Model

variable {D : MultiDiagram 3} {c : BoundaryCoordinates D.Surface 1}
  {hc : (c.coord 0).target = ball 0 4}
  {hdis : Disjoint (c.coord 0).source (circleUnion D ∪ range D.w)} {T : MarkedCircles}
  {i j : Fin 3} {m : Fin D.k} {V : Set (D.Generator i j)} {J : D.PathOn}
  {P : (modelMultiDiagram D c hc hdis T.isTorusSystem).PathOn}

/-- **The two parts of the complex** near a long neck, for the families in the other order. -/
theorem HasCountsAbove.isExtensionCount_reverse (H : HasCountsAbove hc hdis T m V J P)
    {p q : AngleTorus} (hp : p ∈ range (T.circle i) ∩ range (T.circle j))
    (hq : q ∈ range (T.circle i) ∩ range (T.circle j)) (hij : i ≠ j) {W : Set (D.Generator j i)}
    (hWV : W ⊆ swapSet V)
    {W' : Set ((modelMultiDiagram D c hc hdis T.isTorusSystem).Generator j i)}
    (hW : AreAbove hc hdis T.isTorusSystem W W') (hne : p ≠ q)
    (hall : ∀ r ∈ range (T.circle i) ∩ range (T.circle j), r = p ∨ r = q)
    (hpp : 0 ≤ T.discIndex i j p p) (hqq : 0 ≤ T.discIndex i j q q)
    (hpq : 0 ≤ T.discIndex i j p q) :
    IsExtensionCount (restrictCoeff (discs m fun s => J (1 - s)) W W)
      (restrictCoeff (discs (D := modelMultiDiagram D c hc hdis T.isTorusSystem) m
        fun s => P (1 - s)) W' W')
      (restrictCoeff (discs m fun s => J (1 - s)) W W) (hW.lift hq.symm) (hW.lift hp.symm) := by
  have key := fun {r s} (hr : r ∈ range (T.circle i) ∩ range (T.circle j))
      (hs : s ∈ range (T.circle i) ∩ range (T.circle j)) (x y : W) n =>
    discs_reverse (D := modelMultiDiagram D c hc hdis T.isTorusSystem) (m := m) hij P
      (overGenerator hc hdis T.isTorusSystem (swapGenerator y.1) hr)
      (overGenerator hc hdis T.isTorusSystem (swapGenerator x.1) hs) n
  refine ⟨⟨?_, fun x' => ?_⟩, fun x y n => ?_, fun x y n => ?_, fun x y n => ?_⟩
  · rintro (x | x) (y | y) h
    exacts [congrArg _ (hW.lift_inj _ _ h).1, absurd (hW.lift_inj _ _ h).2.symm hne,
      absurd (hW.lift_inj _ _ h).2 hne, congrArg _ (hW.lift_inj _ _ h).1]
  · obtain ⟨x, r, hr, rfl⟩ := hW.exists_eq_lift x'
    rcases hall r hr.symm with rfl | rfl
    exacts [⟨.inr x, rfl⟩, ⟨.inl x, rfl⟩]
  · exact (key hq hq x y n).trans (((H _ (hWV y.2) _ (hWV x.2) q q hq hq hqq n).1 rfl).trans
      (discs_reverse hij J _ _ n).symm)
  · exact (key hp hp x y n).trans (((H _ (hWV y.2) _ (hWV x.2) p p hp hp hpp n).1 rfl).trans
      (discs_reverse hij J _ _ n).symm)
  · exact (key hp hq x y n).trans ((H _ (hWV y.2) _ (hWV x.2) p q hp hq hpq n).2 hne)

end Model

end FurtherProofs.FloerNaturality

end
