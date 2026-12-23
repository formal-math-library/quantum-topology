/-
Lemmas only: the signed twisted matrices of two regular paths are conjugate.
-/
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.Square
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.UnitBlock

/-!
# Continuation for the signed twisted differential

Two regular paths of one choice of data are joined by a generic family.  Its solutions of index
zero, counted with signs and weights, give a matrix that carries the twisted differential of the
first path to that of the second, as their signs balance with those of the discs over each class of
index one.  On a set closed under classes with a strong domain antichain, such as a torsion part of
an admissible diagram, these solutions are finitely many, only the constant goes from a generator to
itself, and all others follow a strict order, so the matrix is invertible (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, p.52).

## Main results

* `FloerTheory.TwistedInfinity.hasStrongDomainAntichain_of_isGradedSet`: graded sets of admissible
  diagrams.
* `FloerTheory.TwistedInfinity.exists_isUnit_mul_signedTwistedMatrix_of_strong`: two paths, on a set
  with a strong domain antichain.
* `FloerTheory.TwistedInfinity.exists_isUnit_mul_signedTwistedMatrix`: on a torsion part.
-/

open scoped ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerTheory.TorsionNonvanishing
open FarFloer.Signs (memberSign)
open FloerTheory.AbsoluteGrading (IsTorsionAt IsGradedSet)
open FloerAnalysis.Weighted (weight weight_add)

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ}

/-- Two signed weighted sums over finitely many points agree when the signs over each value of two
maps have one sum and the weights depend on the value. -/
theorem sum_mul_eq_of_fibres {T T' C : Type*} [Fintype T] [Fintype T'] (f : T → ℤ) (f' : T' → ℤ)
    (g : T → C) (g' : T' → C) (w : C → R)
    (h : ∀ c, ∑ᶠ t : {t // g t = c}, f t.1 = ∑ᶠ t : {t // g' t = c}, f' t.1) :
    ∑ t, (f t : R) * w (g t) = ∑ t, (f' t : R) * w (g' t) := by
  classical
  have := sum_mul_eq_zero_of_fibres (R := R) (Sum.elim f fun t => -f' t) (Sum.elim g g') w
    fun c => ?_
  · rw [Fintype.sum_sum_type] at this
    simpa [← sub_eq_add_neg, sub_eq_zero] using this
  · rw [← finsum_comp_equiv (Equiv.subtypeSum (p := fun t => Sum.elim g g' t = c)).symm,
      finsum_eq_sum_of_fintype, Fintype.sum_sum_type]
    have := h c
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype, ← add_neg_eq_zero,
      ← Finset.sum_neg_distrib] at this
    exact this

/-- **A graded set of an admissible diagram has a strong domain antichain**: two classes of one
index between its members have one multiplicity at the basepoint. -/
theorem hasStrongDomainAntichain_of_isGradedSet {D : PointedDiagram} (hk : D.k = 1)
    (hadm : D.IsAdmissible) {G : Set D.Generator} (hG : IsGradedSet D G) :
    FlavourLevels.HasStrongDomainAntichain D G := by
  intro x hx y hy φ φ' f f' μ hμ hμ' hf hf' hle
  refine FlavourLevels.hasDomainAntichain_of_isAdmissible hadm G x hx y hy φ φ' f f' μ hμ hμ' hf
    hf' (fun i => ?_) hle
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨M, -, hM⟩ := hG x hx y hy
  have key : ∀ (ψ : Cls D.lower D.upper x y) (g : D.Surface → ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ μ →
      IsDomain (range ∘ D.lower) (range ∘ D.upper) ψ g → μ - 2 * g (D.w i) = M := by
    intro ψ g hψ hg
    have h := hM _ ⟨ψ, μ, fun _ => g (D.w i), hψ,
      fun j => Subsingleton.elim i j ▸ (hg _ (D.w_notMem i) _).2 rfl, rfl⟩
    rwa [maslovDifference, Finset.sum_const, Finset.card_univ, Fintype.card_fin, hk, one_smul] at h
  have := key φ f hμ hf
  have := key φ' f' hμ' hf'
  omega

/-- A part is closed under classes. -/
theorem isClassClosed_part {D : PointedDiagram} (hk : D.k = 1) (x : D.Generator) :
    FlavourLevels.IsClassClosed D (part D x) :=
  fun a b h => ⟨fun ha => part_closed hk x a b ha h, fun ⟨_, hm⟩ =>
    let ⟨_, hn⟩ := (mem_part_iff hk).2 h
    ⟨_, hm.trans hn.symm⟩⟩

section Strong

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : AnalyticData D) (hk : D.k = 1)
  {J J' : D.target.Path D.d} (hJ : Δ.IsPath J) (hreg : D.IsMinusRegular 3 J) (hJ' : Δ.IsPath J')
  (hreg' : D.IsMinusRegular 3 J') (os : TamedSystem D) {q : Fin l → D.Surface}
  (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (u : Fin l → R)

include hk hJ hreg hJ' hreg' hq in
/-- **Two regular paths have conjugate twisted matrices** on a set closed under classes with a
strong domain antichain. -/
theorem exists_isUnit_mul_signedTwistedMatrix_of_strong {G : Set D.Generator}
    (hG : FlavourLevels.IsClassClosed D G) (hstrong : FlavourLevels.HasStrongDomainAntichain D G)
    [Fintype G] [DecidableEq G] :
    ∃ P : Matrix G G R, IsUnit P ∧
      signedTwistedMatrix os J' q u G * P = P * signedTwistedMatrix os J q u G := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨K, hjoin, hK, hKreg⟩ := Continuation.exists_genericFamily Δ hp hp' hJ hJ'
  obtain ⟨F₀, hF₀⟩ := Orientation.exists_framedTori D.isCurveFamily_lower D.isCurveFamily_upper
    D.crosses D.contMDiff_lower D.contMDiff_upper
  have htamed : ∀ L, Δ.IsPath L → L ∈ {J |
      Orientation.IsTamedPath (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) J} :=
    fun L hL => FarFloer.Signs.isTamedPath_of_isPath hL
  have hS := FarFloer.Signs.Degeneration.isStraightJoining_of_family Δ hjoin hK
  have hscaled := fun {L} (hL : Δ.IsPath L) c (hc : c ∈ Icc (0 : ℝ) 1) =>
    htamed _ (Δ.toNearlySymmetricData.isPath_scaledPath hL hc)
  have hI := Orientation.scaledPath_zero J ▸ hscaled hJ 0 (left_mem_Icc.2 zero_le_one)
  have hfin := fun a b : G => Δ.finite_point_of_strong hp hp' hk hstrong hJ hreg hJ' hreg' hjoin hK
    hKreg a.2 b.2
  have := fun a b : G => Δ.finite_disc_of_strong hp hp' hk hstrong hJ hreg a.2 b.2
  have := fun a b : G => Δ.finite_disc_of_strong hp hp' hk hstrong hJ' hreg' a.2 b.2
  have := fun a b : G => Fintype.ofFinite (Point (familyPoints K) a.1 b.1)
  have := fun a b : G => Fintype.ofFinite (Disc D.lower D.upper J a.1 b.1)
  have := fun a b : G => Fintype.ofFinite (Disc D.lower D.upper J' a.1 b.1)
  let P : Matrix G G R := Matrix.of fun y a =>
    ∑ t : Point (familyPoints K) a.1 y.1, ((memberSign (a := a.1) (b := y.1) os K t.1.1 t.2.1 : ℤ) :
      R) * weight u (exponent D.lower D.upper q t.1.1)
  have hnn : ∀ {a b : D.Generator} {φ : Cls D.lower D.upper a b}, (familyPoints K a b φ).Nonempty →
      ∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) φ n → 0 ≤ n :=
    fun hne i _ hn => nonneg_familyPoints Δ hK hne (hq i) hn
  have hnn' : ∀ {L : D.target.Path D.d}, Δ.IsPath L → ∀ {a b : D.Generator}
      (t : Disc D.lower D.upper L a b) (i n), IsClassMultiplicity (range ∘ D.lower)
        (range ∘ D.upper) (q i) t.1.1 n → 0 ≤ n := by
    rintro L hL a b ⟨_, _, v, hv, rfl⟩ i n hn
    exact GLUA.isClassMultiplicity_nonneg Δ.toNearlySymmetricData hL hv (hq i) hn
  have hw : ∀ {a b c : D.Generator} {φ : Cls D.lower D.upper a b} {ψ : Cls D.lower D.upper b c},
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) φ n → 0 ≤ n) →
      (∀ i n, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (q i) ψ n → 0 ≤ n) →
      weight u (exponent D.lower D.upper q (juxtapose φ ψ)) =
        weight u (exponent D.lower D.upper q φ) * weight u (exponent D.lower D.upper q ψ) :=
    fun hφ hψ => by rw [exponent_juxtapose hq hφ hψ, weight_add]
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det _).2 ?_, Matrix.ext fun v a => ?_⟩
  · let m : Fin D.k := ⟨0, by omega⟩
    obtain ⟨wt, hwt⟩ := Δ.exists_weight_lt_of_nonempty hk m hjoin hK (S := G) ⊤
      hstrong.eq_zero
    refine isUnit_det_of_strictOrder (r := fun a b => wt b < wt a) (fun a => ?_)
      (fun _ _ _ h h' => h'.trans h) (fun _ => lt_irrefl _) fun a b hab hr => ?_
    · have hzero : ∀ t : Point (familyPoints K) a.1 a.1,
          ∀ p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
            IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) p t.1.1 0 := fun t p hp => by
        obtain ⟨f, hf, hf0⟩ := Continuation.exists_nonneg_isDomain Δ hK t.2.2
        exact (hf p hp 0).2
          (hstrong.eq_zero a.1 a.2 t.1.1 f t.1.2 hf (fun _ => trivial) hf0 p hp).symm
      obtain ⟨hsub, ⟨t⟩⟩ := Nat.card_eq_one_iff_unique.1
        (Δ.natCard_counted_self_zero hp hp' hk m hJ hreg hjoin hK hstrong.hasDomainAntichain a.2)
      have he : exponent D.lower D.upper q t.1.1.1 = 0 := Finsupp.ext fun i =>
        exponent_apply hq (hzero t.1 _ (hq i))
      show IsUnit (∑ s, _)
      rw [Fintype.sum_eq_single t.1 fun s hs => absurd
        (congrArg Subtype.val (hsub.elim ⟨s, hzero s _ (D.w_notMem m)⟩ t)) hs, he]
      rcases FarFloer.Signs.memberSign_point_eq_one_or (o := os) hI hF₀ hS hjoin hK hp hp' hKreg
        t.1 with h | h
      all_goals simp [h, weight]
    · refine Finset.sum_eq_zero fun t _ => ?_
      obtain ⟨n, hn, -⟩ := existsUnique_mult t.1.1 (D.w_notMem m)
      exact absurd (hwt b a n trivial ⟨t, hn⟩) fun h => h.elim (fun h => hab h.1) hr
  · simp only [Matrix.mul_apply, signedTwistedMatrix, Matrix.of_apply, finsum_eq_sum_of_fintype, P]
    have := sum_mul_eq_of_fibres (R := R)
      (fun t : Σ y : G, Disc D.lower D.upper J a.1 y.1 × Point (familyPoints K) y.1 v.1 =>
        os.diskSign (x := a.1) (y := t.1.1) J t.2.1.1.1 t.2.1.2.1 *
          memberSign (a := t.1.1) (b := v.1) os K t.2.2.1.1 t.2.2.2.1)
      (fun t : Σ y : G, Point (familyPoints K) a.1 y.1 × Disc D.lower D.upper J' y.1 v.1 =>
        memberSign (a := a.1) (b := t.1.1) os K t.2.1.1.1 t.2.1.2.1 *
          os.diskSign (x := t.1.1) (y := v.1) J' t.2.2.1.1 t.2.2.2.1)
      (fun t => juxtapose t.2.1.1.1 t.2.2.1.1) (fun t => juxtapose t.2.1.1.1 t.2.2.1.1)
      (fun χ => weight u (exponent D.lower D.upper q χ)) fun χ => ?_
    · rw [Fintype.sum_sigma, Fintype.sum_sigma] at this
      refine Eq.trans ?_ (this.symm.trans ?_)
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        refine Eq.trans ?_ (congrArg (((_ : ℤ) : R) * ·)
          (hw (hnn ⟨_, t.2.2⟩) (hnn' hJ' s))).symm
        push_cast
        ring
      · refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_mul_sum, Finset.sum_comm, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
        refine (congrArg (((_ : ℤ) : R) * ·)
          (hw (hnn' hJ t) (hnn ⟨_, s.2.2⟩))).trans ?_
        push_cast
        ring
    · have hclosed : ∀ y : D.Generator, Cls D.lower D.upper a.1 y → y ∈ G :=
        fun y hy => (hG a.1 y ⟨hy⟩).1 a.2
      let e : {t : Σ y : G, Disc D.lower D.upper J a.1 y.1 ×
          Point (familyPoints K) y.1 v.1 // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
            {t : Σ y, Disc D.lower D.upper J a.1 y × Point (familyPoints K) y v.1 //
              juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        { toFun := fun t => ⟨⟨t.1.1.1, t.1.2⟩, t.2⟩
          invFun := fun t => ⟨⟨⟨t.1.1, hclosed _ t.1.2.1.1.1⟩, t.1.2⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      let e' : {t : Σ y : G, Point (familyPoints K) a.1 y.1 ×
          Disc D.lower D.upper J' y.1 v.1 // juxtapose t.2.1.1.1 t.2.2.1.1 = χ} ≃
            {t : Σ y, Point (familyPoints K) a.1 y × Disc D.lower D.upper J' y v.1 //
              juxtapose t.2.1.1.1 t.2.2.1.1 = χ} :=
        { toFun := fun t => ⟨⟨t.1.1.1, t.1.2⟩, t.2⟩
          invFun := fun t => ⟨⟨⟨t.1.1, hclosed _ t.1.2.1.1.1⟩, t.1.2⟩, t.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      by_cases hχ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ 1
      · exact (finsum_eq_of_bijective e e.bijective fun _ => rfl).trans
          ((FarFloer.Signs.finsum_diskSign_memberSign_eq hk Δ hp hp' hI hF₀ hS hJ hreg
            (htamed _ hJ) (hscaled hJ) hJ' hreg' (htamed _ hJ') (hscaled hJ') hjoin hK hKreg
              hχ).trans (finsum_eq_of_bijective e' e'.bijective fun _ => rfl).symm)
      · have hsum : ∀ {y : D.Generator} (φ : Cls D.lower D.upper a.1 y)
            (ψ : Cls D.lower D.upper y v.1) (i j : ℤ), i + j = 1 →
            IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ i →
            IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ j → juxtapose φ ψ ≠ χ := by
          rintro y φ ψ i j hij hi hj rfl
          exact hχ ((isMaslovIndex_juxtapose D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
            a.1.2 y.2 v.1.2 hi hj 1).2 hij.symm)
        exact (@finsum_of_isEmpty _ _ _
          ⟨fun t => hsum _ _ 1 0 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩ _).trans
            (@finsum_of_isEmpty _ _ _
              ⟨fun t => hsum _ _ 0 1 rfl t.1.2.1.1.2 t.1.2.2.1.2 t.2⟩ _).symm

end Strong

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] (Δ : AnalyticData D) (hk : D.k = 1)
  (hadm : D.IsAdmissible) {J J' : D.target.Path D.d} (hJ : Δ.IsPath J)
  (hreg : D.IsMinusRegular 3 J) (hJ' : Δ.IsPath J') (hreg' : D.IsMinusRegular 3 J')
  (os : TamedSystem D) {x : D.Generator} (hx : IsTorsionAt D x) {q : Fin l → D.Surface}
  (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (u : Fin l → R)
  [Fintype (part D x)]

include hk hadm hJ hreg hJ' hreg' hx hq in
/-- **Two regular paths have conjugate twisted matrices** on a torsion part of an admissible
diagram. -/
theorem exists_isUnit_mul_signedTwistedMatrix [DecidableEq (part D x)] :
    ∃ P : Matrix (part D x) (part D x) R, IsUnit P ∧
      signedTwistedMatrix os J' q u (part D x) * P =
        P * signedTwistedMatrix os J q u (part D x) :=
  exists_isUnit_mul_signedTwistedMatrix_of_strong Δ hk hJ hreg hJ' hreg' os hq u
    (isClassClosed_part hk x)
    (hasStrongDomainAntichain_of_isGradedSet hk hadm (isGradedSet_part hx))

end FloerTheory.TwistedInfinity

end
