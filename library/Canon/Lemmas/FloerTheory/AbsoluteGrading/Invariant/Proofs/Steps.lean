/-
Models of quadruples and short steps give maps that keep a degree.
-/
import Canon.Lemmas.FloerTheory.AbsoluteGrading.Invariant.Proofs.Relation
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusIsotopy

/-!
# Graded maps of models and short steps

The coefficients of the map of a model quadruple come from classes of triangles of index zero
through the top generator, so a law for the degree at the two ends of such classes makes the map
keep the degree.  For the bands of a short step the law is that of `IsMoveDegree`: so a short step
gives graded equivalence on graded sets that its triangles respect.  Interchanging the two systems
changes the sign of the degree, so the equivalence passes to the interchanged diagrams.

## Main results

* `FloerTheory.AbsoluteGrading.hasGradedMap_of_quadrupleModel`: the maps of a model.
* `FloerTheory.AbsoluteGrading.areDegreeKeptEquivalentOn_of_step`: short steps.
* `FloerTheory.AbsoluteGrading.AreDegreeKeptEquivalentOn.of_dual`: interchanged systems.
-/

open Set Function Filter Topology Manifold3 HeegaardFloer FloerAnalysis
open FloerAnalysis.FlavourLevels FloerAnalysis.Isotopy
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.AbsoluteGrading

variable {δ : PointedDegree} {C D D' C' : PointedDiagram} {T : Set C.Generator}
  {S : Set D.Generator} {S' : Set D'.Generator} {T' : Set C'.Generator}

/-- **One pair of regular paths suffices** for a graded map between sets graded equivalent to the
ends. -/
theorem hasGradedMap_of_exists (e : AreDegreeKeptEquivalentOn δ C T D S)
    (e' : AreDegreeKeptEquivalentOn δ C' T' D' S') {A : AnalyticData D} {A' : AnalyticData D'}
    {J : PlusPath D} {J' : PlusPath D'} (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J')
    (m : Fin D.k) (m' : Fin D'.k)
    (h : ∀ N : ℕ, ∃ f, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') f ∧
      ShiftsDegrees (setPotential δ D S) (setPotential δ D' S') f) :
    HasGradedMap δ C T C' T' := by
  intro B B' L L' hL hL' l l' N
  have := C.finite_generator
  have := D.finite_generator
  have := D'.finite_generator
  have := C'.finite_generator
  obtain ⟨g, hg, hgd⟩ := (e B A L J hL hJ l m N).1
  obtain ⟨f, hf, hfd⟩ := h N
  obtain ⟨g', hg', hgd'⟩ := (e' B' A' L' J' hL' hJ' l' m' N).2
  exact ⟨_, (hg.comp hf (setCount_of_neg l L T) (setCount_of_neg m J S)
    (setCount_of_neg m' J' S')).comp hg' (setCount_of_neg l L T) (setCount_of_neg m' J' S')
    (setCount_of_neg l' L' T'), (hgd.convolve hfd).convolve hgd'⟩

/-- An equivalence of the counts on all generators that respects two closed sets is one on them,
and keeps degrees there when its coefficients at the first set do. -/
theorem exists_isEquivUpTo_setCount_shift (hS : IsClassClosed D S) (hS' : IsClassClosed D' S')
    {N : ℕ} {m : Fin D.k} {m' : Fin D'.k} {J : PlusPath D} {J' : PlusPath D'}
    {f : ↥(univ : Set D.Generator) → ↥(univ : Set D'.Generator) → ℤ → ZMod 2}
    (hf : RespectsBlock f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S'))
    (hd : ∀ x y n, x.1 ∈ S → f x y n ≠ 0 → δ D' y.1 = δ D x.1 + 2 * n)
    (h : IsEquivUpTo N (plusCount D m J) (plusCount D' m' J') f) :
    ∃ g, IsEquivUpTo N (setCount D m J S) (setCount D' m' J' S') g ∧
      ShiftsDegrees (setPotential δ D S) (setPotential δ D' S') g := by
  have := D.finite_generator
  have := D'.finite_generator
  let ε : ∀ (E : PointedDiagram) (V : Set E.Generator),
      V ≃ ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) := fun E V =>
    ⟨fun x => ⟨⟨x.1, trivial⟩, x.2⟩, fun x => ⟨x.1.1, x.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hR := h.restrict (plusCount_of_neg m J) (plusCount_of_neg m' J') (hS.respectsBlock m J)
    (hS'.respectsBlock m' J') hf
  let pot : ∀ (E : PointedDiagram) (V : Set E.Generator),
      ↥(Subtype.val ⁻¹' V : Set ↥(univ : Set E.Generator)) → ℚ := fun E _ x => δ E x.1.1
  have hl : ∀ E V, ShiftsDegrees (setPotential δ E V) (pot E V) (mapCoeff (ZMod 2) (ε E V)) :=
    fun E V => shiftsDegrees_mapCoeff fun _ => rfl
  have hr : ∀ E V, ShiftsDegrees (pot E V) (setPotential δ E V)
      (mapCoeff (ZMod 2) (ε E V).symm) := fun E V => shiftsDegrees_mapCoeff fun _ => rfl
  have hmid : ShiftsDegrees (pot D S) (pot D' S')
      (restrictCoeff f (Subtype.val ⁻¹' S) (Subtype.val ⁻¹' S')) :=
    fun x y n => hd x.1 y.1 n x.2
  exact ⟨_, ((isEquivUpTo_mapCoeff (ε D S) fun _ _ _ _ _ => rfl).comp hR (setCount_of_neg m J S)
    (fun x y => plusCount_of_neg m J x.1 y.1) fun x y => plusCount_of_neg m' J' x.1 y.1).comp
    (isEquivUpTo_mapCoeff (c' := setCount D' m' J' S') (ε D' S').symm fun _ _ _ _ _ => rfl)
    (setCount_of_neg m J S) (fun x y => plusCount_of_neg m' J' x.1 y.1)
    (setCount_of_neg m' J' S'),
    ((hl D S).convolve hmid).convolve (hr D' S')⟩

/-- **The maps of a model keep the degree** when the ends of the classes of triangles through its
top have the degree of a product. -/
theorem hasGradedMap_of_quadrupleModel
    (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
      M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
      (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
      Δ.HoldsForGenericPaths fun J =>
        Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
    (hsq : ∀ E : PointedDiagram, E.IsAdmissible → ∀ A : AnalyticData E,
      A.HoldsForGenericPath fun J => E.hatDifferential J ∘ₗ E.hatDifferential J = 0)
    (hends : HasLevelEnds) {M : MultiDiagram 4} (hk : M.k = 1) (hadm : M.IsAdmissible)
    {Δ : MultiAnalyticData M}
    {O : Set (EndomorphismPath 𝓘(ℝ, Fin M.d → ℂ) (SymmetricProductSpace M.Surface M.d))}
    {θ : M.Generator 1 2} {θ' : M.Generator 2 3} {θ'' : M.Generator 1 3}
    (hq : HS.QuadrupleModel Δ ∅ O θ θ' θ'') (hjumps : HS.HasPrescribedJumps M θ)
    (htop : MinusMoves.IsTopOfDegree M θ)
    (hhat : AreHatEquivalentForGenericPaths (Δ.pairData 0 1 (by decide)) ∅
      (Δ.pairData 0 2 (by decide)) ∅)
    {U : Set (M.pair 0 1 (by decide)).Generator} {U' : Set (M.pair 0 2 (by decide)).Generator}
    (hU : IsClassClosed _ U) (hU' : IsClassClosed _ U')
    (hclass : ∀ x y, Nonempty (TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
      (torus (range ∘ M.curve 2)) x.1 θ.1 y.1) → (x ∈ U ↔ y ∈ U'))
    (hval : ∀ x y (n : ℤ), x ∈ U → y ∈ U' →
      ∀ ψ : TriangleClass (torus (range ∘ M.curve 0)) (torus (range ∘ M.curve 1))
        (torus (range ∘ M.curve 2)) x.1 θ.1 y.1,
      IsTriangleIndex (range ∘ M.curve 0) (range ∘ M.curve 1) (range ∘ M.curve 2) ψ 0 →
      (∀ i, IsTriangleMultiplicity (M.w i) ψ n) → δ _ y = δ _ x + 2 * n)
    (e : AreDegreeKeptEquivalentOn δ C T (M.pair 0 1 (by decide)) U)
    (e' : AreDegreeKeptEquivalentOn δ C' T' (M.pair 0 2 (by decide)) U') :
    HasGradedMap δ C T C' T' := by
  obtain ⟨m⟩ : Nonempty (Fin M.k) := ⟨⟨0, by omega⟩⟩
  obtain ⟨H₁, H₂, hH₁, hH₂, hhat⟩ := hhat
  obtain ⟨J, K, hJ₁, hJ₂, hf, hlevel, hcycle⟩ := HS.exists_quadrupleFacts_and hq
    (fun i j hij => hsq _ (hadm.pair hij.ne) (Δ.pairData i j hij.ne))
    (fun u hu hv => htri M Δ u hadm hu hv) (fun _ => ⟨_, HS.isLevelSystem_zero M⟩)
    (R := fun J K => MinusTriangle.LevelEnds (M.curve 0) (M.curve 1) (M.curve 2) (M.w m) (J 0 1)
      (J 1 2) (J 0 2) (K 0 1 2) ∧
        (M.pair 1 2 (by decide)).hatDifferential (J 1 2) (Finsupp.single θ 1) = 0)
    (holdsForGenericPaths_and_pair (i₀ := 1) (j₀ := 2) (by decide)
      (P := fun J => (M.pair 1 2 (by decide)).hatDifferential J (Finsupp.single θ 1) = 0)
      hq.cycle₁₂ (hends M m Δ hk hadm))
    (fun J => ∀ b : Bool, cond b (H₁ J) (IsPlusRegular (Δ.pairData 0 1 (by decide)) J))
    (fun J => ∀ b : Bool, cond b (H₂ J) (IsPlusRegular (Δ.pairData 0 2 (by decide)) J))
    ((Δ.pairData 0 1 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨holdsForGenericPath_isPlusRegular _, hH₁⟩))
    ((Δ.pairData 0 2 (by decide)).holdsForGenericPath_forall
      (Bool.forall_bool.2 ⟨holdsForGenericPath_isPlusRegular _, hH₂⟩))
  obtain ⟨f, hfcls, hfN⟩ := exists_isEquivUpTo_of_quadrupleFacts hk m hf
    (HS.rankLE_of_areEquivalent (hhat _ _ (hJ₁ true) (hJ₂ true))).2 hlevel
    fun y n => MinusMoves.levelCount_eq_zero_of_isTopOfDegree hk m hjumps htop hcycle y n
  have : Subsingleton (Fin M.k) := hk ▸ inferInstance
  refine hasGradedMap_of_exists e e' (hJ₁ false) (hJ₂ false) m m fun N => ?_
  refine exists_isEquivUpTo_setCount_shift hU hU'
    (fun x y n hne => hclass x.1 y.1 ⟨(hfcls x y n hne).choose⟩) (fun x y n hx hne => ?_) (hfN N)
  obtain ⟨ψ, hψ, hψn⟩ := hfcls x y n hne
  exact hval x.1 y.1 n hx ((hclass x.1 y.1 ⟨ψ⟩).1 hx) ψ hψ fun i => by
    rwa [Subsingleton.elim i m]

/-- The identity carries a set of tuples to itself under the same circles. -/
theorem isImageSet_range_eq {D : PointedDiagram} {a a' c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c) (hx' : CurveFamily.Crosses a' c')
    (V : Set (SymmetricProductSpace D.Surface D.d)) :
    IsImageSet (D := withCircles ha hc hx) (D' := withCircles ha' hc' hx')
      (Transport.realMap (Diffeomorph.refl 𝓘(ℂ) D.Surface ∞)) (Subtype.val ⁻¹' V)
      (Subtype.val ⁻¹' V) := fun _ x y q e e' => by
  show x.1 ∈ V ↔ y.1 ∈ V
  rw [e, e']
  exact Iff.rfl

/-- **The same circles give graded equivalence** on a graded closed set of tuples, which stays
graded. -/
theorem areDegreeKeptEquivalentOn_of_range_eq (hδ : IsMoveDegree δ) {D : PointedDiagram}
    {a a' c c' : Fin D.d → Circle → D.Surface}
    (ha : IsDiagramFamily D a) (ha' : IsDiagramFamily D a') (hc : IsDiagramFamily D c)
    (hc' : IsDiagramFamily D c') (hx : CurveFamily.Crosses a c)
    (hx' : CurveFamily.Crosses a' c') (ea : range (range ∘ a') = range (range ∘ a))
    (ec : range (range ∘ c') = range (range ∘ c)) (hk : D.k = 1)
    (hadm : (withCircles ha hc hx).IsAdmissible) (hadm' : (withCircles ha' hc' hx').IsAdmissible)
    {V : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles ha hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles ha' hc' hx') (Subtype.val ⁻¹' V))
    (hgr : IsGradedSet (withCircles ha hc hx) (Subtype.val ⁻¹' V)) :
    AreDegreeKeptEquivalentOn δ (withCircles ha hc hx) (Subtype.val ⁻¹' V)
        (withCircles ha' hc' hx') (Subtype.val ⁻¹' V) ∧
      IsGradedSet (withCircles ha' hc' hx') (Subtype.val ⁻¹' V) := by
  have he := isPointedDiffeomorphism_realMap (D := withCircles ha hc hx)
    (D' := withCircles ha' hc' hx') (σ := Diffeomorph.refl 𝓘(ℂ) D.Surface ∞) ea.symm ec.symm
    (image_id _)
  have hanti := hasDomainAntichain_of_isAdmissible hadm (Subtype.val ⁻¹' V)
  have hanti' := hasDomainAntichain_of_isAdmissible hadm' (Subtype.val ⁻¹' V)
  have himg := isImageSet_range_eq ha ha' hc hc' hx hx' V
  exact ⟨areDegreeKeptEquivalentOn_of_isPointedDiffeomorphism hδ hk _ he hV hV' hanti hanti' himg
      hgr,
    hgr.of_matched (hk.symm ▸ Nat.one_pos) (hk.symm ▸ Nat.one_pos)
      ((isStepRelation_areMatchedEquivalentUpTo 0).holdsAtRegularPaths_of_isPointedDiffeomorphism
        (D := withCircles ha hc hx) hasPlusPersistence hk _ he ⟨hk, hanti, hV⟩ ⟨hk, hanti', hV'⟩
        himg)⟩

/-- A graded set stays graded when the two systems are interchanged. -/
theorem IsGradedSet.dual (h : IsGradedSet D S) :
    IsGradedSet (Duality.dual D) (Duality.dualGenerator D ⁻¹' S) := fun x hx y hy =>
  (existsUnique_congr fun d => Duality.hasDegreeDifference_dual_iff D x y d).2
    (h _ hy _ hx)

/-- **Interchanging the systems**: graded sets are graded equivalent when the interchanged ones
are. -/
theorem AreDegreeKeptEquivalentOn.of_dual (hδ : IsMoveDegree δ) (hk : D.k = 1) (hk' : D'.k = 1)
    (hgr : IsGradedSet D S) (hgr' : IsGradedSet D' S')
    (h : AreDegreeKeptEquivalentOn δ (Duality.dual D) (Duality.dualGenerator D ⁻¹' S)
      (Duality.dual D') (Duality.dualGenerator D' ⁻¹' S')) :
    AreDegreeKeptEquivalentOn δ D S D' S' := by
  intro A A' J J' hJ hJ' m m' N
  have := D.finite_generator
  have := D'.finite_generator
  have := (Duality.dual D).finite_generator
  have := (Duality.dual D').finite_generator
  let σ : ∀ (E : PointedDiagram) (V : Set E.Generator),
      V ≃ ↥(Duality.dualGenerator E ⁻¹' V) := fun E V =>
    ((Duality.dualGenerator E).subtypeEquiv fun _ => Iff.rfl).symm
  have key : ∀ (E : PointedDiagram) (V : Set E.Generator) [Finite E.Generator]
      [Finite (Duality.dual E).Generator] (l : Fin E.k) (L : PlusPath E), E.k = 1 →
      IsGradedSet E V →
      AreShiftEquivalentUpTo N (setPotential δ E V)
        (fun x => -setPotential δ (Duality.dual E) (Duality.dualGenerator E ⁻¹' V) x)
        (setCount E l L V) fun x y =>
        setCount (Duality.dual E) l (Duality.reversePath 𝓘(ℝ, Fin E.d → ℂ) L)
          (Duality.dualGenerator E ⁻¹' V) y x :=
    fun E V _ _ l L hkE hV => .of_eq (σ E V) (fun x => by
      have := hδ.dual E hkE (σ E V x).1 (hV.isTorsionAt (σ E V x).2)
      simp only [setPotential, this, neg_neg]
      simp [σ]) fun x y n _ _ => by
      refine (plusCount_dual l L ⟨(σ E V y).1, mem_univ _⟩ ⟨(σ E V x).1, mem_univ _⟩ n).trans ?_
      simp [σ, setCount]
  have hneg : ∀ (E : PointedDiagram) (l : Fin E.k) (L : PlusPath E) (V : Set E.Generator) x y n,
      n < 0 → setCount E l L V y x n = 0 := fun E l L V x y n => setCount_of_neg l L V y x n
  exact ((key D S m J hk hgr).trans (h _ _ _ _ hJ.dual hJ'.dual m m' N).swap
      (setCount_of_neg m J S) (hneg (Duality.dual D) m _ _) (hneg (Duality.dual D') m' _ _)).trans
    (key D' S' m' J' hk' hgr').symm
    (setCount_of_neg m J S) (hneg (Duality.dual D') m' _ _) (setCount_of_neg m' J' S')

variable (hδ : IsMoveDegree δ)
  (htri : ∀ (M : MultiDiagram 4) (Δ : MultiAnalyticData M) (u : Finset M.Surface),
    M.IsAdmissible → (∀ p ∈ u, p ∉ ⋃ i, ⋃ c, range (M.curve i c)) →
    (∀ φ, M.IsMultiPeriodicDomain φ → ∑ p ∈ u, φ p = 0) →
    Δ.HoldsForGenericPaths fun J =>
      Δ.HoldsForGenericTriangleFamilies J fun K _ => HS.TriangleFacts M u J K)
  (hbands : ∀ (D : PointedDiagram) (z : Finset D.Surface) (Q : Set D.Surface)
    (G : Fin D.d → ℝ × ℝ → D.Surface) (r φ η₀ : ℝ), 0 < r → r < 1 → 0 < η₀ →
    Real.sin φ ≠ 0 → (∀ p ∈ z, p ∉ circleSet D.lower) →
    ∀ h : ∀ η ∈ Ioo 0 η₀, IsBandModel D (z : Set D.Surface) Q G
        ![0, (r, 0), (η * Real.cos φ, -(η * Real.sin φ))],
      ∀ᶠ η in 𝓝[>] (0 : ℝ), ∀ hη : η ∈ Ioo 0 η₀, BandComputations (h η hη))
  (hends : HasLevelEnds)

include hδ htri hbands hends in
/-- **A short step gives a graded map** on closed graded sets that the triangles of its bands
respect. -/
theorem hasGradedMap_of_step {D : PointedDiagram} (hk : D.k = 1) {Q : Set D.Surface}
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    {V V' : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hgr : IsGradedSet (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hgr' : IsGradedSet (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hresp : RespectsSteps D D.lower c c' V V') :
    HasGradedMap δ (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V') := by
  classical
  have hz : ∀ p ∈ (∅ : Finset D.Surface), p ∉ circleSet D.lower := by simp
  obtain ⟨φ, η₀, hη₀, hφ, hb⟩ := exists_isBandModel hc hc' hx hx' hQ hwit hG h0
    (show (0 : ℝ) < 1 / 4 by norm_num) (by norm_num) h1 hoff
  obtain ⟨η, hC, hη⟩ := ((hbands D ∅ Q G (1 / 4) φ η₀ (by norm_num) (by norm_num) hη₀ hφ hz
    hb).and (Ioo_mem_nhdsGT hη₀)).exists
  set h := hb η hη
  have hadm : (bandQuadruple h).IsAdmissible := isAdmissible_bandQuadruple h
  obtain ⟨Δ⟩ := MultiDiagram.nonempty_multiAnalyticData (bandQuadruple h)
  obtain ⟨O, hq⟩ := (hC hη).exists_quadrupleModel hz Δ
  -- the two pairs are the two ends
  have er : range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 0) = range ∘ c :=
    funext fun i => by
      show range (bandCurve G _ i) = range (c i)
      rw [Matrix.cons_val_zero, hG.range_bandCurve_zero, h0]
  have er' : range ∘ bandCurve G
      (![0, ((1 / 4 : ℝ), (0 : ℝ)), (η * Real.cos φ, -(η * Real.sin φ))] 1) = range ∘ c' :=
    funext fun i => by
      show range (bandCurve G _ i) = range (c' i)
      rw [Matrix.cons_val_one, Matrix.cons_val_zero, hG.range_bandCurve, h1]
      simp [wave]
  have e0 := congrArg range er
  have e1 := congrArg range er'
  have hadm₀ : (withCircles (isDiagramFamily_lower D) hc hx).IsAdmissible :=
    isAdmissible_withCircles _ hc hx hwit
  have hadm₁ : (withCircles (isDiagramFamily_lower D) hc' hx').IsAdmissible :=
    isAdmissible_withCircles _ hc' hx'
      ((h.isCircleWitness 1).of_range_eq fun i => (congrFun er' i).symm)
  -- the hat complexes of the two pairs are equivalent
  have I : IsoInputs :=
    { diffeomorphism := fun E E' e z he hE hz A A' =>
        areEquivalentForGenericPaths_of_offCurves E E' e he hE A A' z hz
      meet := fun _ A _ _ hP hQ => A.toNearlySymmetricData.exists_of_holdsForGenericPath hP hQ }
  have s0 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc hx, ∅⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 0) (h.crosses 0), ∅⟩ :=
    sameHat_of_range_eq I rfl e0 hadm₀ (by simp)
  have s1 : SameHat ⟨withCircles (isDiagramFamily_lower D) hc' hx', ∅⟩
      ⟨withCircles (isDiagramFamily_lower D) (h.isDiagramFamily 1) (h.crosses 1), ∅⟩ :=
    sameHat_of_range_eq I rfl e1 hadm₁ (by simp)
  have hhat := ((s0.symm.trans I (stepInvariance_of_inputs
    { iso := I
      nonempty_data := fun M => MultiDiagram.nonempty_multiAnalyticData M
      square := MinusMoves.holdsForGenericPath_hatSquare
      triangles := htri
      models := hasBandModels_of_computations hbands }
    D ∅ Q hc hc' hx hx' G hQ hwit hG h0 h1 hoff hz)).trans I s1).equiv
      (Δ.pairData 0 1 (by decide)) (Δ.pairData 0 2 (by decide))
  have hU := isClassClosed_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc
    (h.isDiagramFamily 0) hx (h.crosses 0) rfl er hV
  have hU' := isClassClosed_of_range_eq (isDiagramFamily_lower D) (isDiagramFamily_lower D) hc'
    (h.isDiagramFamily 1) hx' (h.crosses 1) rfl er' hV'
  obtain ⟨e, hgU⟩ := areDegreeKeptEquivalentOn_of_range_eq hδ (isDiagramFamily_lower D)
    (isDiagramFamily_lower D) hc (h.isDiagramFamily 0) hx (h.crosses 0) rfl e0 hk hadm₀
    (isAdmissible_withCircles _ _ _ (h.isCircleWitness 0)) hV hU hgr
  obtain ⟨e', -⟩ := areDegreeKeptEquivalentOn_of_range_eq hδ (isDiagramFamily_lower D)
    (isDiagramFamily_lower D) hc' (h.isDiagramFamily 1) hx' (h.crosses 1) rfl e1 hk hadm₁
    (isAdmissible_withCircles _ _ _ (h.isCircleWitness 1)) hV' hU' hgr'
  have hband : IsBandFamily (range D.w) G := ⟨hG.isBand, hG.eq_of_apply_eq, fun i p hp hm =>
    hG.notMem i p hp (Or.inl (Or.inl hm))⟩
  refine hasGradedMap_of_quadrupleModel htri MinusMoves.holdsForGenericPath_hatSquare hends
    (M := bandQuadruple h) hk hadm hq (h.hasPrescribedJumps _)
    (fun y => h.exists_class_from_bandTop 0 1 (by decide) y) hhat
    (U := Subtype.val ⁻¹' V) (U' := Subtype.val ⁻¹' V') hU hU'
    (fun x y hne => hresp G hband h0 h1 hoff x.1 y.1 (er ▸ x.2) (er' ▸ y.2) ?_)
    (fun x y n hxU _ ψ hψ hψn => ?_) e e'
  · show Nonempty (TriangleClass (torus (range ∘ D.lower)) (torus (range ∘ c))
      (torus (range ∘ c')) x.1 (stepTop G) y.1)
    rw [← er, ← er']
    exact hne
  · have key : δ ((bandQuadruple h).pair 0 2 (by decide)) y -
        δ ((bandQuadruple h).pair 0 1 (by decide)) x = -((0 - 2 * n : ℤ) : ℚ) :=
      hδ.step D (isDiagramFamily_lower D) (h.isDiagramFamily 0) (h.isDiagramFamily 1)
      (h.crosses 0) (h.crosses 1) G hk hband (fun i => (congrFun er i).trans (h0 i))
      (fun i => (congrFun er' i).trans (h1 i)) hoff x y 0 n (hgU.isTorsionAt hxU) ⟨ψ, hψ, hψn⟩
    push_cast at key
    linarith

include hδ htri hbands hends in
/-- **A short step gives graded equivalence** on closed graded sets that the triangles of its
bands, in either direction, respect. -/
theorem areDegreeKeptEquivalentOn_of_step {D : PointedDiagram} (hk : D.k = 1) {Q : Set D.Surface}
    {c c' : Fin D.d → Circle → D.Surface} (hc : IsDiagramFamily D c) (hc' : IsDiagramFamily D c')
    (hx : CurveFamily.Crosses D.lower c) (hx' : CurveFamily.Crosses D.lower c')
    {G : Fin D.d → ℝ × ℝ → D.Surface} (hQ : Q.Finite)
    (hwit : IsCircleWitness (range D.w) Q D.lower c)
    (hG : IsBandFamily (range D.w ∪ ↑(∅ : Finset D.Surface) ∪ Q) G)
    (h0 : ∀ i, range (c i) = range fun t => G i (t, 0))
    (h1 : ∀ i, range (c' i) = range fun t => G i (t, 1 / 4 * Real.sin t))
    (hoff : ∀ i t, Real.sin t = 0 → G i (t, 0) ∉ circleSet D.lower)
    {V V' : Set (SymmetricProductSpace D.Surface D.d)}
    (hV : IsClassClosed (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hV' : IsClassClosed (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hgr : IsGradedSet (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V))
    (hgr' : IsGradedSet (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V'))
    (hresp : RespectsSteps D D.lower c c' V V') (hresp' : RespectsSteps D D.lower c' c V' V) :
    AreDegreeKeptEquivalentOn δ (withCircles (isDiagramFamily_lower D) hc hx) (Subtype.val ⁻¹' V)
      (withCircles (isDiagramFamily_lower D) hc' hx') (Subtype.val ⁻¹' V') := by
  have hw := hG.isSmoothCircleIsotopy_bandCurve (v := 0) (v' := (1 / 4, 0)) (by simp) (by norm_num)
  have hwit' : IsCircleWitness (range D.w) Q D.lower c' := by
    refine ((hwit.of_range_eq (c' := bandCurve G 0) fun i => by
      rw [hG.range_bandCurve_zero, h0]).move ((finite_range D.w).union hQ).isClosed subset_rfl
      (isSmoothCircleIsotopy_mono hw (union_subset (subset_union_left.trans subset_union_left)
        subset_union_right))).of_range_eq fun i => ?_
    rw [hG.range_bandCurve, h1]
    simp [wave]
  -- the new circles as cores of sheared bands
  have htwo : ∃ a b, IsTwoCrossing (fun θ => 0 - 1 / 4 * Real.sin θ) a b := by
    obtain ⟨a, b, hab⟩ := exists_isTwoCrossing_sin_sub (f := fun _ => (0 : ℝ)) (K := 1 / 4)
      contDiff_const (fun _ => rfl) (fun θ => by norm_num) fun θ => by simp
    exact ⟨b, a + 2 * π, by simpa using hab.neg_fun⟩
  obtain ⟨G', hG', h0', h1', hoff'⟩ := hG.exists_normalForm
    (f := fun _ θ => 1 / 4 * Real.sin θ) (g := fun _ _ => 0)
    (fun _ => contDiff_const.mul Real.contDiff_sin) (fun _ => contDiff_const)
    (fun _ θ => by simp) (fun _ θ => rfl)
    (fun _ θ => by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      linarith [Real.abs_sin_le_one θ])
    (fun _ θ => by simp) (fun _ => htwo) (show (0 : ℝ) < 1 / 4 by norm_num)
  exact areDegreeKeptEquivalentOn_of_hasGradedMap
    (hasGradedMap_of_step (D := D) hδ htri hbands hends hk hc hc' hx hx' hQ hwit hG h0 h1 hoff hV
      hV' hgr hgr' hresp)
    (hasGradedMap_of_step (D := D) hδ htri hbands hends hk hc' hc hx' hx hQ hwit' hG'
      (fun i => (h1 i).trans (h0' i).symm) (fun i => (h0 i).trans (h1' i).symm) (fun i t ht => by
        obtain ⟨u, hu, e⟩ := hoff' i t ht
        rw [e, hu]
        exact hoff i u (by linarith)) hV' hV hgr' hgr hresp')

end FloerTheory.AbsoluteGrading

end
