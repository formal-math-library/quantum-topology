/-
Lemmas only: one family of strips serves continuation modulo two and over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.StripSigns
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.SignedMoves

/-!
# Signed continuation maps

Between two regular paths of an admissible diagram a regular family over the strip gives the
continuation map modulo two and, for all systems of orientations at once, signed counts of the same
strips that induce an isomorphism over the integers (Ozsváth and Szabó, *Holomorphic disks and
topological invariants for closed three-manifolds*, Theorem 4.1, p.52).

## Main results

* `FurtherProofs.ContactClass.memberCount_continuation`: the signed counts of a given family.
* `FurtherProofs.ContactClass.orientedCount_eq_tamedCount`: the counts of the differential.
* `FurtherProofs.ContactClass.exists_signedContinuation`: the continuation maps.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Continuation HeegaardFloer
  FloerAnalysis.Orientation
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open FarFloer.ContactIndependence (signedStripCount)

noncomputable section

namespace FurtherProofs.ContactClass

section Signs

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {α β : Fin d → Circle → S}

omit [RiemannSurface S] [Nonempty S] in
/-- A count with signs reduces to the number of the points. -/
theorem cast_weightCount {A : Gen α β → Gen α β → Type*} {f : ∀ x y, A x y → Cls α β x y}
    {w : ∀ x y, A x y → ℤ} {z : S} {x y : Gen α β} {n : ℤ}
    (hfin : Finite (DiscLevels.Counted f z x y n)) (hw : ∀ a, w x y a = 1 ∨ w x y a = -1) :
    ((DiscLevels.weightCount f w z x y n : ℤ) : ZMod 2) =
      Nat.card (DiscLevels.Counted f z x y n) := by
  have := Fintype.ofFinite (DiscLevels.Counted f z x y n)
  rw [DiscLevels.weightCount, finsum_eq_sum_of_fintype, Int.cast_sum, Nat.card_eq_fintype_card,
    ← Finset.card_univ, Finset.card_eq_sum_ones, Nat.cast_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases hw a.1 with h | h <;> simp [h]

end Signs

section Family

variable {D : PointedDiagram} {S : Set D.Generator} (A : AnalyticData D) {p : ℝ≥0∞}
  [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k)
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)
  {K : ℝ → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hjoin : IsPathJoining K J₀ J₁ 1) (hK : ∀ t, A.IsPath (K t))
  (hreg : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
    ∀ u ∈ familyPoints K x y φ, (∃ z z', u z ≠ u z') →
      IsRegularMember p K (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u)

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg in
/-- **The signed counts of a family.**  For every system for tamed paths the signed counts of the
solutions of a given regular family reduce to the numbers of solutions, come from solutions, commute
with the signed counts of the two paths, and have units on the diagonal at multiplicity zero,
otherwise lowering a weight there; with a strong antichain they have finite support and lower a
weight in every multiplicity. -/
theorem memberCount_continuation (õ : TamedOrientations D)
    (hS : FlavourLevels.IsClassClosed D S) (hanti : FlavourLevels.HasDomainAntichain D S) :
    (∀ a b n, n < 0 → memberCount õ m K S a b n = 0) ∧
      (∀ a b n, (memberCount õ m K S a b n : ZMod 2) =
        DiscLevels.pointCount (familyPoints K) (D.w m) a.1 b.1 n) ∧
      (∀ a b n, memberCount õ m K S a b n ≠ 0 → ∃ φ : Cls D.lower D.upper a.1 b.1,
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n ∧
          (familyPoints K a.1 b.1 φ).Nonempty) ∧
      FlavourLevels.convolve (memberCount õ m K S) (tamedCount õ m J₁ S) =
        FlavourLevels.convolve (tamedCount õ m J₀ S) (memberCount õ m K S) ∧
      (∀ x, IsUnit (memberCount õ m K S x x 0)) ∧
      (∃ wt : S → Set S, ∀ x y, memberCount õ m K S x y 0 ≠ 0 → y = x ∨ wt y < wt x) ∧
      (FlavourLevels.HasStrongDomainAntichain D S →
        FlavourLevels.HasFiniteSupport (memberCount õ m K S) ∧
        ∃ wt : S → Set S, ∀ x y n, memberCount õ m K S x y n ≠ 0 →
          (y = x ∧ n = 0) ∨ wt y < wt x) := by
  classical
  obtain ⟨F₀, hF₀⟩ := exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
    D.contMDiff_lower D.contMDiff_upper
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hI := isTamedPath_complexPath D
  have hJS := FarFloer.Signs.Degeneration.isStraightJoining_of_family A hjoin hK
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  have := D.finite_generator
  have : Finite S := Subtype.finite
  let ε : ∀ x y : D.Generator, Point (familyPoints K) x y → ℤ :=
    fun x y t => FarFloer.Signs.memberSign (a := x) (b := y) õ K t.1.1 t.2.1
  have hε : ∀ x y t, ε x y t = 1 ∨ ε x y t = -1 := fun x y t =>
    FarFloer.Signs.memberSign_point_eq_one_or hI hF₀ hJS hjoin hK hp hp' hreg t
  set F := memberCount õ m K S
  have hnn : ∀ {J}, A.IsPath J → ∀ (x y : D.Generator) (t : Disc D.lower D.upper J x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n := by
    rintro J hJ x y ⟨_, _, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hnnN : ∀ x y (t : Point (familyPoints K) x y) n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n → 0 ≤ n :=
    fun x y t => hN.nonneg x y _ ⟨_, t.2.2⟩
  have hfin : ∀ {J}, A.IsPath J → D.IsMinusRegular p J → ∀ x ∈ S, ∀ y ∈ S, ∀ n,
      Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
    fun hJ hr x hx y hy n => A.finite_levelDisc hp hp' hJ hr hk m hw hanti hx hy n
  have hclosed : ∀ x y : D.Generator, x ∈ S → Nonempty (Cls D.lower D.upper x y) → y ∈ S :=
    fun x y hx hc => (hS x y hc).1 hx
  have hcomm : FlavourLevels.convolve F (tamedCount õ m J₁ S) =
      FlavourLevels.convolve (tamedCount õ m J₀ S) F := by
    refine funext fun x => funext fun v => funext fun n => (DiscLevels.convolve_weightCount_comm
      (wA := fun a b (t : Disc D.lower D.upper J₀ a b) =>
        õ.diskSign (x := a) (y := b) J₀ t.1.1 t.2.1)
      (wB := ε) (wA' := ε)
      (wB' := fun a b (t : Disc D.lower D.upper J₁ a b) =>
        õ.diskSign (x := a) (y := b) J₁ t.1.1 t.2.1) (D.w_notMem m)
      (hnn hJ₀) hnnN hclosed (hfin hJ₀ hr₀) hN.finite hnnN (hnn hJ₁) hN.finite (hfin hJ₁ hr₁)
      fun χ _ => ?_).symm
    by_cases hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1
    · exact FarFloer.Signs.finsum_diskSign_memberSign_eq hk A hp hp' hI hF₀ hJS hJ₀ hr₀
        (FarFloer.Signs.isTamedPath_of_isPath hJ₀) (fun c hc => isTamedPath_scaledPath A hJ₀ hc)
        hJ₁ hr₁ (FarFloer.Signs.isTamedPath_of_isPath hJ₁)
        (fun c hc => isTamedPath_scaledPath A hJ₁ hc) hjoin hK hreg hχ
    · have hsum : ∀ {y : D.Generator} (φ : Cls D.lower D.upper x.1 y)
          (ψ : Cls D.lower D.upper y v.1) (i j : ℤ), i + j = 1 →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i →
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j → juxtapose φ ψ ≠ χ := by
        rintro y φ ψ i j hij hi hj rfl
        exact hχ ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
          x.1.2 y.2 v.1.2 hi hj 1).2 hij.symm)
      have h₀ : IsEmpty {t : Σ y, Disc D.lower D.upper J₀ x.1 y × Point (familyPoints K) y v.1 //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 1 0 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      have h₁ : IsEmpty {t : Σ y, Point (familyPoints K) x.1 y × Disc D.lower D.upper J₁ y v.1 //
          juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        ⟨fun t => hsum t.1.2.1.1.1 t.1.2.2.1.1 0 1 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩
      exact (@finsum_of_isEmpty _ _ _ h₀ _).trans (@finsum_of_isEmpty _ _ _ h₁ _).symm
  have hF : ∀ a b n, n < 0 → F a b n = 0 :=
    fun a b n hn => DiscLevels.weightCount_of_neg hnnN a.1 b.1 hn
  have hdiag : ∀ x : S, IsUnit (F x x 0) := fun x => by
    have hcard := A.natCard_counted_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti x.2
    obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1 hcard
    show IsUnit (DiscLevels.weightCount _ _ _ _ _ _)
    rw [DiscLevels.weightCount, finsum_eq_single _ t fun b hb => absurd (hsub.elim b t) hb]
    exact Int.isUnit_iff.2 (hε _ _ t.1)
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt_of_nonempty hk m hjoin hK ⊥ hanti.eq_zero
  refine ⟨hF, fun a b n => ?_, fun a b n hne => ?_, hcomm, hdiag, ⟨wt, fun x y hne =>
    (hwt x y 0 (zero_mem _) (DiscLevels.nonempty_of_weightCount_ne_zero hne)).imp_left And.left⟩,
    fun hstrong => ?_⟩
  · exact cast_weightCount (hN.finite a.1 a.2 b.1 b.2 n) (hε _ _)
  · obtain ⟨t⟩ := DiscLevels.nonempty_of_weightCount_ne_zero hne
    exact ⟨t.1.1.1, t.2, t.1.2.1, t.1.2.2⟩
  obtain ⟨wt', hwt'⟩ := A.exists_weight_lt_of_nonempty hk m hjoin hK (S := S) ⊤ hstrong.eq_zero
  refine ⟨⟨hF, fun a b => ?_⟩, wt', fun x y n hne => hwt' x y n (AddSubmonoid.mem_top n)
    (DiscLevels.nonempty_of_weightCount_ne_zero hne)⟩
  have := A.finite_point_of_strong hp hp' hk hstrong hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg a.2 b.2
  exact (DiscLevels.finite_setOf_exists_isClassMultiplicity
    (fun t : Point (familyPoints K) a.1 b.1 => t.1.1) (D.w_notMem m)).subset fun n hn =>
      (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩

end Family

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}

omit [CompactSpace Y] in
/-- The coefficients over the integers are the counts of a tamed system with the same signs. -/
theorem orientedCount_eq_tamedCount {hd : 0 < D.genus + 1 - 1} {S : Set D.Generator}
    (or : D.Orientations) (õ : TamedOrientations (pointed D hd))
    (h : ∀ ⦃x y : D.Generator⦄ (φ : Cls D.lower D.upper x y) J r b, (data D hd).IsPath J →
      r.IsOver φ → b.IsFraming (r.operator J) (stripSections _) (stripTargets _) (stripForms _) →
        õ.sign φ J r b = CoherentOrientation.sign or φ J r b)
    {J : D.StructurePath} (hJ : IsRegular D hd J)
    (hS : FlavourLevels.HasDomainAntichain (pointed D hd) S) :
    orientedCount or J = tamedCount õ (0 : Fin 1) J S := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  obtain ⟨l, w, hw⟩ := (data D hd).exists_range_eq_marked
  have := (pointed D hd).finite_generator
  funext a b n
  refine (integralHomology_count_eq_weightCount or J (fun x y ⟨⟨φ, _⟩, _, u, hu, _⟩ n hn =>
      GLUA.isClassMultiplicity_nonneg (data D hd).toNearlySymmetricData hJ.1 hu
        ((pointed D hd).w_notMem (0 : Fin 1)) hn) ((pointed D hd).w_notMem (0 : Fin 1))
    ((data D hd).finite_levelDisc (by norm_num) ENNReal.ofNat_ne_top hJ.1 hJ.2 rfl (0 : Fin 1) hw
      hS a.2 b.2 n)).trans (finsum_congr fun t => ?_)
  exact FarFloer.Signs.diskSign_eq_of_sign_eq (o := õ) (o' := or)
    (FarFloer.Signs.isTamedPath_of_isPath (A := data D hd) hJ.1) hJ.1
    (fun r b hr hb => (h _ _ r b hJ.1 hr hb).symm) _

variable {f : Flavour} {s : Manifold.VectorFieldClass (𝓡 3) Y}

/-- **Signed continuation maps.**  A regular family over the strip between two regular paths of an
admissible diagram has, for all orientations, signed counts of its strips that reduce to its counts
modulo two and induce an isomorphism over the integers. -/
theorem exists_signedContinuation [Fact (1 ≤ (3 : ℝ≥0∞))] (hd : 0 < D.genus + 1 - 1)
    (hadm : D.IsAdmissibleFor f s) {J J' : D.StructurePath} (hJ : IsRegular D hd J)
    (hJ' : IsRegular D hd J') {K : ℝ → D.StructurePath} (hjoin : IsPathJoining K J J' 1)
    (hK : ∀ t, (data D hd).IsPath (K t))
    (hreg : ∀ (x y : (pointed D hd).Generator)
      (φ : Cls (pointed D hd).lower (pointed D hd).upper x y),
        ∀ u ∈ familyPoints (D := pointed D hd) K x y φ, (∃ z z', u z ≠ u z') → IsRegularMember 3 K
          (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 u) :
    ∃ m : D.homology J f (D.spinGenerators s) ≃ₗ[(ZMod 2)[X]] D.homology J' f (D.spinGenerators s),
      InducesOnHomology (continuationChainMap D f s fun s t => K t s) m.toLinearMap ∧
      ∀ or : D.Orientations, ∃ (F : D.spinGenerators s → D.spinGenerators s → ℤ → ℤ)
        (e : D.integralHomology or J f (D.spinGenerators s) ≃ₗ[ℤ[X]]
          D.integralHomology or J' f (D.spinGenerators s)),
        (F = fun x y => signedStripCount D.basepoint or J (fun s t => K t s) 1 x.1 y.1) ∧
        (∀ x y k, k < 0 → F x y k = 0) ∧
        FlavourLevels.IsSummable F f.levels ∧
        (∀ x y k, (F x y k : ZMod 2) = continuationCount (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint (fun s t => K t s) x.1.1 y.1.1 k) ∧
        (∀ x y k, F x y k ≠ 0 → ∃ φ : WhitneyClass (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1.1 y.1.1,
            IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ k ∧
            (continuationModuli 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (fun s t => K t s)
              (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1 φ).Nonempty) ∧
        (∀ x, IsUnit (F x x 0)) ∧
        (∃ wt : D.spinGenerators s → Set (D.spinGenerators s),
          ∀ x y, F x y 0 ≠ 0 → y = x ∨ wt y < wt x) ∧
        InducesOnHomology (cG := orientedCount or J) (cG' := orientedCount or J')
          (levelMap F f.levels) e.toLinearMap := by
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨m, hm, -, hbij⟩ := FloerTheory.ContinuationEdge.exists_bijective_inducesOnHomology' D hd
    hadm hJ.1 hJ.2 hJ'.1 hJ'.2 hjoin hK hreg
  refine ⟨.ofBijective m hbij, hm, fun or => ?_⟩
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (A := data D hd) or
  have hS := isClassClosed_spinGenerators' hd (D := D) s
  have hμ := AnalyticBridge.hasIndexPairing D (subset_refl (D.spinGenerators s))
  have hanti : FlavourLevels.HasDomainAntichain (pointed D hd) (D.spinGenerators s) := by
    by_cases h : (-1 : ℤ) ∈ f.levels
    · exact (AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible
        (hadm.1 h) hμ).hasDomainAntichain
    · exact AnalyticBridge.hasDomainAntichain_of_isWeaklyAdmissible (hadm.2 h) hμ
  obtain ⟨hF, hmod, hne, hcomm, hdiag, hwt, hstr⟩ := memberCount_continuation (data D hd) hp hp' rfl
    (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2 hjoin hK hreg õ hS hanti
  have hN := (data D hd).mapInputs hp hp' rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2 hjoin hK hreg hanti
  have hcount : (memberCount õ (0 : Fin 1) K (D.spinGenerators s) :
      D.spinGenerators s → D.spinGenerators s → ℤ → ℤ) = fun x y =>
        signedStripCount D.basepoint or J (fun s t => K t s) 1 x.1 y.1 :=
    funext fun x => funext fun y => funext fun k =>
      have := hN.finite x.1 x.2 y.1 y.2 k
      (signedStripCount_eq_memberCount hd hJ.1 (hjoin.mono (by norm_num)) hK
        (FloerTheory.ContinuationEdge.isStripFamily_of_isPathJoining' D hd hjoin hK) hõ
        (fun _ _ _ _ => MinusContinuation.isRegularMember_of_mem (A := data D hd) hp hp' hjoin hK
          hreg) x y k).symm
  set F : D.spinGenerators s → D.spinGenerators s → ℤ → ℤ :=
    memberCount õ (0 : Fin 1) K (D.spinGenerators s)
  rw [← orientedCount_eq_tamedCount or õ hõ hJ hanti,
    ← orientedCount_eq_tamedCount or õ hõ hJ' hanti] at hcomm
  have := (pointed D hd).finite_generator
  have : Finite (D.spinGenerators s) := Subtype.finite
  have hc : ∀ {P : D.StructurePath} (x y : D.spinGenerators s) (n : ℤ), n < 0 →
      orientedCount or P x y n = 0 := fun _ _ _ hn => if_pos hn
  suffices H : FlavourLevels.IsSummable F f.levels ∧
      ∃ e : D.integralHomology or J f (D.spinGenerators s) →ₗ[ℤ[X]]
        D.integralHomology or J' f (D.spinGenerators s),
        InducesOnHomology (cG := orientedCount or J) (cG' := orientedCount or J')
          (levelMap F f.levels) e ∧ Function.Bijective e by
    obtain ⟨hs, e, he, heb⟩ := H
    exact ⟨F, .ofBijective e heb, hcount, hF, hs, fun x y k => (hmod x y k).trans
      (FloerTheory.ContinuationEdge.continuationCount_eq_pointCount' D hd K x.1 y.1 k).symm,
      hne, hdiag, hwt, he⟩
  by_cases h : (-1 : ℤ) ∈ f.levels
  · have hstrong := AnalyticBridge.hasStrongDomainAntichain_of_isStronglyAdmissible (hd := hd)
      (hadm.1 h) hμ
    obtain ⟨hFs, wt, hwt'⟩ := hstr hstrong
    have hs : ∀ {P : D.StructurePath}, IsRegular D hd P → FlavourLevels.HasFiniteSupport
        (orientedCount or P : D.spinGenerators s → D.spinGenerators s → ℤ → ℤ) := fun {P} hP =>
      ⟨hc, fun a b => by
        have := (data D hd).finite_disc_of_strong hp hp' rfl hstrong hP.1 hP.2 a.2 b.2
        rw [orientedCount_eq_tamedCount or õ hõ hP hanti]
        exact (DiscLevels.finite_setOf_exists_isClassMultiplicity
          (fun t : Disc D.lower D.upper P a.1 b.1 => t.1.1)
          ((pointed D hd).w_notMem (0 : Fin 1))).subset fun n hn =>
            (DiscLevels.nonempty_of_weightCount_ne_zero hn).elim fun t => ⟨t.1, t.2⟩⟩
    exact ⟨hFs.isSummable _, FloerTheory.InducesOnHomology.exists_bijective_of_convolve_eq
      (G := D.spinGenerators s) (G' := D.spinGenerators s) f hc hc hF ((hs hJ).isSummable _)
      ((hs hJ').isSummable _) (hFs.isSummable _) (((hs hJ).convolve hFs).isSummable _) hcomm
      (FlavourLevels.bijective_levelMap_of_isTriangular (e := Equiv.refl _) (E := wt)
        ⟨hdiag, hwt'⟩ (hFs.isSummable _))⟩
  · have hb := bddBelow_levels_of_neg_one_notMem' (f := f) h
    obtain ⟨wt, hwt'⟩ := hwt
    exact ⟨FlavourLevels.isSummable_of_bddBelow hF hb,
      FloerTheory.InducesOnHomology.exists_bijective_of_convolve_eq
        (G := D.spinGenerators s) (G' := D.spinGenerators s) f hc hc hF
        (FlavourLevels.isSummable_of_bddBelow hc hb) (FlavourLevels.isSummable_of_bddBelow hc hb)
        (FlavourLevels.isSummable_of_bddBelow hF hb)
        (FlavourLevels.isSummable_of_bddBelow (fun x y n hn => by
          simp [FlavourLevels.convolve, Finset.Icc_eq_empty (by omega : ¬ (0 : ℤ) ≤ n)]) hb) hcomm
        (FlavourLevels.bijective_levelMap_of_triangular_zero (e := Equiv.refl _) (E := wt) hF hdiag
          hwt' hb)⟩

end FurtherProofs.ContactClass

end
