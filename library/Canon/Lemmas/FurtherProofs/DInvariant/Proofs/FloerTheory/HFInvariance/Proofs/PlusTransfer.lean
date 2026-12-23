import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.DiffeomorphismMatched
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.RatioFinite
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.Invariance.Proofs.SignedDiscs

/-!
# Diffeomorphic placed diagrams with a domain antichain

With a domain antichain alone the counts near a parameter of a deformation agree only up to a
given multiplicity.  For each multiplicity some map of systems of orientations keeps the
differences and gives equivalent counts up to it.  As there are finitely many systems up to ratio
one, some map does so for arbitrarily large multiplicities, and then the homology of plus is
isomorphic (Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed
three-manifolds*, Theorem 6.1, and §4.2).

## Main definitions

* `HeegaardFloer.CountsMatched N P Q`: systems with equivalent counts up to `N`.

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.areEquivalentUpTo_tamedCount`: two regular paths of any
  data.
* `FurtherProofs.DInvariant.HeegaardFloer.signedMatched_plus_of_countsMatched`: all multiplicities
  give a matching.
*
  `FurtherProofs.DInvariant.HeegaardFloer.signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour`:
  every flavour. -/

open scoped Manifold ContDiff Topology ENNReal Polynomial

open Set Function Filter FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

open FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily

open HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport HeegaardFloer.CurveFamily

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

/-- Commuting coefficients that are triangular in multiplicity zero are bijective on hat
homology. -/
theorem isHatBijective_of_triangular_zero {R G α : Type*} [CommRing R] [Finite G] [Preorder α]
    {E : G → α} {c c' F : G → G → ℤ → R} (hF : ∀ x y n, n < 0 → F x y n = 0)
    (hcomm : convolve F c' = convolve c F) (hunit : ∀ x, IsUnit (F x x 0))
    (hlt : ∀ x y, F x y 0 ≠ 0 → y = x ∨ E y < E x) : IsHatBijective c c' F := by
  obtain ⟨hinj, hsurj⟩ := bijective_levelMap_of_triangular_zero (e := Equiv.refl G) (E := E)
    (L := HeegaardFloer.Flavour.hat.levels) hF hunit hlt bddBelow_singleton
  have hhat := levelMap_hat_comm fun x y => congrFun (congrFun (congrFun hcomm x) y) 0
  refine ⟨fun v _ ⟨e, he⟩ => ?_, fun w hw => ?_⟩
  · obtain ⟨u, rfl⟩ := hsurj e
    exact ⟨u, hinj (by rw [← hhat, he])⟩
  · obtain ⟨v, hv⟩ := hsurj w
    exact ⟨v, hinj (by rw [← hhat, hv, hw, map_zero]), by rw [hv, sub_self]; exact zero_mem _⟩

/-- Equivalent counts up to a multiplicity are equivalent up to smaller ones. -/
theorem AreEquivalentUpTo.mono_le {R G G' : Type*} [CommRing R] {c : G → G → ℤ → R}
    {c' : G' → G' → ℤ → R} {N N' : ℕ} (h : AreEquivalentUpTo N c c') (hN : N' ≤ N) :
    AreEquivalentUpTo N' c c' :=
  have hN' : (N' : ℤ) ≤ N := by exact_mod_cast hN
  ⟨h.1.imp fun _ hf =>
      ⟨hf.eq_zero_of_neg, fun x y n hn => hf.comm x y n (hn.trans hN'), hf.isHatBijective⟩,
    h.2.imp fun _ hg =>
      ⟨hg.eq_zero_of_neg, fun x y n hn => hg.comm x y n (hn.trans hN'), hg.isHatBijective⟩⟩

end FurtherProofs.DInvariant.FloerAnalysis.FlavourLevels

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

section Paths

variable {D : PointedDiagram} {S : Set D.Generator}

/-- **Counts at two regular paths of any data are equivalent up to every multiplicity**, on a set
closed under classes with a domain antichain. -/
theorem areEquivalentUpTo_tamedCount (hk : D.k = 1) (hS : IsClassClosed D S)
    (hanti : HasDomainAntichain D S) {A A' : AnalyticData D} {J J' : PlusPath D}
    (hJ : IsPlusRegular A J) (hJ' : IsPlusRegular A' J') (m m' : Fin D.k)
    (õ : TamedOrientations D) (N : ℕ) :
    AreEquivalentUpTo N (tamedCount õ m J S) (tamedCount õ m' J' S) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have := D.finite_generator
  have : Finite S := Subtype.finite
  rw [Subsingleton.elim m' m]
  let Neg : PlusPath D → Prop := fun K => ∀ a b n, n < 0 → tamedCount õ m K S a b n = 0
  have one : ∀ (B : AnalyticData D) (K K' : PlusPath D), B.IsPath K → B.IsPath K' →
      D.IsMinusRegular 3 K → D.IsMinusRegular 3 K' →
      AreEquivalentUpTo N (tamedCount õ m K S) (tamedCount õ m K' S) ∧ Neg K ∧ Neg K' := by
    intro B K K' h h' hr hr'
    have side : ∀ K K' : PlusPath D, B.IsPath K → B.IsPath K' →
        D.IsMinusRegular 3 K → D.IsMinusRegular 3 K' →
        ∃ F, IsEquivUpTo N (tamedCount õ m K S) (tamedCount õ m K' S) F := by
      intro K K' h h' hr hr'
      obtain ⟨F, hF, hcomm, hunit, ⟨wt, hwt⟩, -⟩ :=
        exists_tamedContinuation B hp hp' hk m h hr h' hr' õ hS hanti
      exact ⟨F, .of_convolve_eq hF hcomm
          (FloerAnalysis.FlavourLevels.isHatBijective_of_triangular_zero hF hcomm hunit hwt)⟩
    exact ⟨⟨side K K' h h' hr hr', side K' K h' h hr' hr⟩,
      fun a b _ hn => SignedStages.tamedCount_of_neg õ (A := B) ⟨h, hr⟩ m a b hn,
      fun a b _ hn => SignedStages.tamedCount_of_neg õ (A := B) ⟨h', hr'⟩ m a b hn⟩
  exact (A.rel_of_two_data A' (fun K => D.IsMinusRegular 3 K)
    (R := fun K K' => AreEquivalentUpTo N (tamedCount õ m K S) (tamedCount õ m K' S) ∧
      Neg K ∧ Neg K')
    (fun _ _ _ h h' => ⟨h.1.trans h'.1 h.2.1 h.2.2 h'.2.2, h.2.1, h'.2.2⟩)
    (one A) (one A')
    (fun B _ => by
      obtain ⟨G, hG, hGd, hGP⟩ := AnalyticData.holdsForGenericPath_isMinusRegular B hp hp'
      exact ⟨G, hG, hGd, fun J hJ => (hGP J hJ).2⟩) hJ.1 hJ.2 hJ'.1 hJ'.2).1

end Paths

section Ratio

variable {D : PointedDiagram} {o o₁ o₂ : TamedOrientations D} {x y : D.Generator}
  {φ : Cls D.lower D.upper x y} {ε ε' : ℤˣ}

/-- A system has ratio one to itself. -/
theorem hasSignRatio_tamed_self (o : TamedOrientations D) (φ : Cls D.lower D.upper x y) :
    HasSignRatio (x := x) (y := y) o o φ 1 := by
  obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed o o φ
  simpa using SignedStages.hasSignRatio_mul ha ha

/-- A ratio read backwards. -/
theorem hasSignRatio_tamed_symm (h : HasSignRatio (x := x) (y := y) o o₁ φ ε) :
    HasSignRatio (x := x) (y := y) o₁ o φ ε := by
  simpa using SignedStages.hasSignRatio_mul h (hasSignRatio_tamed_self o φ)

/-- Ratios compose. -/
theorem hasSignRatio_tamed_trans (h : HasSignRatio (x := x) (y := y) o o₁ φ ε)
    (h' : HasSignRatio (x := x) (y := y) o₁ o₂ φ ε') :
    HasSignRatio (x := x) (y := y) o o₂ φ (ε * ε') :=
  SignedStages.hasSignRatio_mul (hasSignRatio_tamed_symm h) h'

end Ratio

variable {Y : Type} [TopologicalSpace Y] {N : ℕ} {P Q R : PlacedSet Y}

/-- Systems of ratio one have the same differences. -/
theorem HasTamedDifference.congr_ratio_one {õ õ' õ₁ õ₁' : TamedOrientations P.diagram}
    {δ : C(Y, Circle) →* ℤˣ} (h : HasTamedDifference P õ õ' δ)
    (h₁ : ∀ (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y),
      HasSignRatio õ õ₁ φ 1)
    (h₁' : ∀ (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y),
      HasSignRatio õ' õ₁' φ 1) : HasTamedDifference P õ₁ õ₁' δ :=
  fun x hx φ T θ hw hT hdual => by
    simpa using hasSignRatio_tamed_trans (hasSignRatio_tamed_symm (h₁ x x φ))
      (hasSignRatio_tamed_trans (h x hx φ T θ hw hT hdual) (h₁' x x φ))

/-- Two placed sets have systems with equivalent counts up to `N`: one map of systems keeps the
differences and gives equivalent counts up to `N` at all regular paths. -/
def CountsMatched (N : ℕ) (P Q : PlacedSet Y) : Prop :=
  ∃ μ : TamedOrientations P.diagram → TamedOrientations Q.diagram,
    (∀ õ õ' δ, HasTamedDifference P õ õ' δ → HasTamedDifference Q (μ õ) (μ õ') δ) ∧
    ∀ (A : AnalyticData P.diagram) (A' : AnalyticData Q.diagram) J J',
      IsPlusRegular A J → IsPlusRegular A' J' →
        ∀ (m : Fin P.diagram.k) (m' : Fin Q.diagram.k) õ,
          AreEquivalentUpTo N (tamedCount õ m J P.gens) (tamedCount (μ õ) m' J' Q.gens)

/-- Equivalent counts up to `N` compose. -/
theorem CountsMatched.trans (h : CountsMatched N P Q) (h' : CountsMatched N Q R)
    (hk : 0 < Q.diagram.k) : CountsMatched N P R := by
  obtain ⟨μ, hμ, hc⟩ := h
  obtain ⟨ν, hν, hc'⟩ := h'
  refine ⟨ν ∘ μ, fun õ õ' δ hd => hν _ _ δ (hμ õ õ' δ hd), fun A A'' J J'' hJ hJ'' m m'' õ => ?_⟩
  obtain ⟨A'⟩ := Diag.nonempty_analyticData Q.diagram
  obtain ⟨K, hK⟩ := exists_isPlusRegular A'
  have := P.diagram.finite_generator
  have := Q.diagram.finite_generator
  have := R.diagram.finite_generator
  exact (hc A A' J K hJ hK m ⟨0, hk⟩ õ).trans (hc' A' A'' K J'' hK hJ'' ⟨0, hk⟩ m'' (μ õ))
    (fun a b _ hn => SignedStages.tamedCount_of_neg õ hJ m a b hn)
    (fun a b _ hn => SignedStages.tamedCount_of_neg (μ õ) hK ⟨0, hk⟩ a b hn)
    fun a b _ hn => SignedStages.tamedCount_of_neg (ν (μ õ)) hJ'' m'' a b hn

/-- A map of systems that keeps differences and gives equal counts up to `N` at some regular
paths gives equivalent counts up to `N`. -/
theorem countsMatched_of_tamedCount_eq (hkP : P.diagram.k = 1) (hkQ : Q.diagram.k = 1)
    (hP : IsClassClosed P.diagram P.gens) (hPa : HasDomainAntichain P.diagram P.gens)
    (hQ : IsClassClosed Q.diagram Q.gens) (hQa : HasDomainAntichain Q.diagram Q.gens)
    {A₀ : AnalyticData P.diagram} {J₀ : PlusPath P.diagram} (hJ₀ : IsPlusRegular A₀ J₀)
    {A₁ : AnalyticData Q.diagram} {K : PlusPath Q.diagram} (hK : IsPlusRegular A₁ K)
    (μ : TamedOrientations P.diagram → TamedOrientations Q.diagram)
    (hμ : ∀ õ õ' δ, HasTamedDifference P õ õ' δ → HasTamedDifference Q (μ õ) (μ õ') δ)
    (E : P.gens ≃ Q.gens)
    (h : ∀ õ (m : Fin P.diagram.k) (m' : Fin Q.diagram.k) a b (n : ℤ), 0 ≤ n → n ≤ N →
      tamedCount (μ õ) m' K Q.gens (E a) (E b) n = tamedCount õ m J₀ P.gens a b n) :
    CountsMatched N P Q := by
  refine ⟨μ, hμ, fun A A' J J' hJ hJ' m m' õ => ?_⟩
  have := P.diagram.finite_generator
  have := Q.diagram.finite_generator
  have hneg : ∀ {D : PointedDiagram} {S : Set D.Generator} {B : AnalyticData D} {L : PlusPath D},
      IsPlusRegular B L → ∀ (o : TamedOrientations D) (i : Fin D.k) (a b : S) (n : ℤ), n < 0 →
        tamedCount o i L S a b n = 0 :=
    fun hL o i a b _ hn => SignedStages.tamedCount_of_neg o hL i a b hn
  exact ((areEquivalentUpTo_tamedCount hkP hP hPa hJ hJ₀ m m õ N).trans
    (AreEquivalentUpTo.of_eq E fun a b n h0 hn => h õ m m' a b n h0 hn)
    (hneg hJ õ m) (hneg hJ₀ õ m) (hneg hK (μ õ) m')).trans
    (areEquivalentUpTo_tamedCount hkQ hQ hQa hK hJ' m' m' (μ õ) N)
    (hneg hJ õ m) (hneg hK (μ õ) m') (hneg hJ' (μ õ) m')

/-- **Equivalent counts up to every multiplicity give a matching on plus**: finitely many systems
up to ratio one, so one map of systems serves all multiplicities. -/
theorem signedMatched_plus_of_countsMatched (hkP : P.diagram.k = 1) (hkQ : Q.diagram.k = 1)
    (hP : IsClassClosed P.diagram P.gens) (hPa : HasDomainAntichain P.diagram P.gens)
    (hQ : IsClassClosed Q.diagram Q.gens) (hQa : HasDomainAntichain Q.diagram Q.gens)
    (h : ∀ N, CountsMatched N P Q) : SignedMatched .plus P Q := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  choose μ hμ hc using h
  obtain ⟨ι, key, hι, hkey⟩ := exists_finite_key_systems P.diagram
  obtain ⟨ι', key', hι', hkey'⟩ := exists_finite_key_systems Q.diagram
  let cls : TamedOrientations P.diagram → range key := fun õ => ⟨key õ, mem_range_self õ⟩
  choose sec hsec using fun c : range key => c.2
  have hone : ∀ õ (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y),
      HasSignRatio õ (sec (cls õ)) φ 1 := fun õ => hkey _ _ (hsec (cls õ)).symm
  obtain ⟨g, hg⟩ := Finite.exists_infinite_fiber fun N : ℕ => fun c => key' (μ N (sec c))
  obtain ⟨N₀, hN₀⟩ := (Set.infinite_coe_iff.1 hg).nonempty
  refine ⟨fun õ => μ N₀ (sec (cls õ)), fun _ _ õ õ' δ hd =>
      hμ N₀ _ _ δ (hd.congr_ratio_one (hone õ) (hone õ')),
    fun A A' => ⟨IsPlusRegular A, IsPlusRegular A', holdsForGenericPath_isPlusRegular A,
      holdsForGenericPath_isPlusRegular A', fun J J' hJ hJ' m m' õ => ?_⟩⟩
  have := P.diagram.finite_generator
  have := Q.diagram.finite_generator
  have : Finite P.gens := Subtype.finite
  have : Finite Q.gens := Subtype.finite
  have hsq : ∀ {D : PointedDiagram} {S : Set D.Generator} {B : AnalyticData D} {L : PlusPath D}
      (_ : D.k = 1) (_ : IsPlusRegular B L) (_ : IsClassClosed D S)
      (_ : HasDomainAntichain D S) (o : TamedOrientations D) (i : Fin D.k) (v),
      levelMap (tamedCount o i L S) Flavour.plus.levels
        (levelMap (tamedCount o i L S) Flavour.plus.levels v) = 0 := by
    intro D S B L hk hL hS hS' o i v
    have := D.finite_generator
    have : Finite S := Subtype.finite
    exact levelMap_plus_sq_eq_zero
      (fun a b _ hn => SignedStages.tamedCount_of_neg o hL i a b hn)
      (fun a b n => congrFun (congrFun (congrFun
        (FloerTheory.convolve_signedDiscs_self_eq_zero B hk hL.1 i o hL.2
          (fun _ hK => FarFloer.Signs.isTamedPath_of_isPath hK) hS hS') a) b) n) v
  refine nonempty_linearEquiv_plus
    (fun a b _ hn => SignedStages.tamedCount_of_neg õ hJ m a b hn)
    (fun a b _ hn => SignedStages.tamedCount_of_neg _ hJ' m' a b hn)
    (hsq hkP hJ hP hPa õ m) (hsq hkQ hJ' hQ hQa _ m') fun N => ?_
  obtain ⟨N', hN', hle⟩ := (Set.infinite_coe_iff.1 hg).exists_gt N
  have hsame := hkey' _ _ ((congrFun hN₀ (cls õ)).trans (congrFun hN' (cls õ)).symm)
  rw [← tamedCount_eq_of_hasSignRatio_one (hone õ) m J P.gens,
    ← tamedCount_eq_of_hasSignRatio_one hsame m' J' Q.gens]
  exact (hc N' A A' J J' hJ hJ' m m' _).mono_le hle.le

section Deformation

variable {D₀ : PointedDiagram} {S' : Type} [TopologicalSpace S'] [ChartedSpace ℂ S']
  [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')

/-- **Equivalent counts near a parameter**, up to a given multiplicity, in both directions. -/
theorem eventually_countsMatched_deformedPlaced (hk : D₀.k = 1) (lb ub : Set Y)
    (ι : D₀.Surface → Y) {V : Set D₀.Generator} (hV : IsClassClosed D₀ V)
    (hanti : HasDomainAntichain D₀ V) (N : ℕ) (t₀ : ℝ) :
    ∀ᶠ t in 𝓝 t₀,
      CountsMatched N (deformedPlaced F lb ub ι V t₀) (deformedPlaced F lb ub ι V t) ∧
        CountsMatched N (deformedPlaced F lb ub ι V t) (deformedPlaced F lb ub ι V t₀) := by
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D₀
  obtain ⟨J₀, hJ₀⟩ := exists_isPlusRegular (F.dataAt A₀ t₀)
  filter_upwards [eventually_exists_tamedCount_eq F A₀ hk hJ₀ hanti N] with t ht
  obtain ⟨K, hK, μ, ν, hμ, hν, hμν, hcount⟩ := ht
  have : Subsingleton (Fin D₀.k) := by rw [hk]; infer_instance
  set e : deformedSet F V t₀ ≃ deformedSet F V t :=
    ((F.diagramAt t₀).pushGenerator (F.identify t₀ t)
      (F.isOrientationPreservingOn_identify t₀ t)).subtypeEquiv (mem_deformedSet_iff F V t₀ t)
  have hg : ∀ p, (ι ∘ F.toBase t) (F.identify t₀ t p) = (ι ∘ F.toBase t₀) p := fun p =>
    congrArg ι ((F.toBase t).apply_symm_apply (F.toBase t₀ p))
  have hdiff := fun (õ õ' : TamedOrientations (F.diagramAt t₀))
      (o o' : TamedOrientations (F.diagramAt t)) (δ : C(Y, Circle) →* ℤˣ) =>
    hasTamedDifference_pushforward_iff (D := F.diagramAt t₀) (T := F.At t)
      (h := F.identify t₀ t) (hh := F.isOrientationPreservingOn_identify t₀ t) (lb := lb) (ub := ub)
      (g := ι ∘ F.toBase t₀) (g' := ι ∘ F.toBase t) hg (G := deformedSet F V t₀)
      (G' := deformedSet F V t) (mem_deformedSet_iff F V t₀ t) (õ := õ) (õ' := õ') (o := o)
      (o' := o') (δ := δ)
  have hcl := isClassClosed_deformedSet F hV
  have hantit := fun s => hasDomainAntichain_deformedSet F hanti s
  refine ⟨countsMatched_of_tamedCount_eq (P := deformedPlaced F lb ub ι V t₀)
      (Q := deformedPlaced F lb ub ι V t) hk hk (hcl t₀) (hantit t₀) (hcl t) (hantit t) hJ₀ hK μ
      (fun õ õ' δ hd => (hdiff õ õ' (μ õ) (μ õ') δ ?_).1 hd) e
      fun õ m m' a b n _ hn => by rw [Subsingleton.elim m' m]; exact hcount õ m a b n hn,
    countsMatched_of_tamedCount_eq (P := deformedPlaced F lb ub ι V t)
      (Q := deformedPlaced F lb ub ι V t₀) hk hk (hcl t) (hantit t) (hcl t₀) (hantit t₀) hK hJ₀ ν
      (fun o o' δ hd => (hdiff (ν o) (ν o') o o' δ ?_).2 hd) e.symm
      fun o m m' a b n _ hn => ?_⟩
  · intro x y φ ε
    refine ⟨hμ õ õ' x y φ ε, fun h => ?_⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed õ õ' (x := x) (y := y) φ
    rwa [SignedStages.hasSignRatio_tamed_unique h (hμ õ õ' x y φ a ha)]
  · intro x y φ ε
    refine ⟨fun h => ?_, hν o o' x y φ ε⟩
    obtain ⟨a, ha⟩ := exists_hasSignRatio_tamed o o'
      (x := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) x)
      (y := (F.diagramAt t₀).pushGenerator (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) y)
      ((F.diagramAt t₀).pushClass (F.identify t₀ t)
        (F.isOrientationPreservingOn_identify t₀ t) x.1 y.1 φ)
    rwa [SignedStages.hasSignRatio_tamed_unique h (hν o o' x y φ a ha)]
  · obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    rw [Subsingleton.elim m' m, e.symm_apply_apply, e.symm_apply_apply]
    exact (hcount (ν o) m a b n hn).symm.trans
      (congrFun (congrFun (congrFun (hμν o m K (deformedSet F V t)) _) _) _).symm

/-- **Any two parameters have equivalent counts** up to a given multiplicity. -/
theorem countsMatched_deformedPlaced (hk : D₀.k = 1) (lb ub : Set Y) (ι : D₀.Surface → Y)
    {V : Set D₀.Generator} (hV : IsClassClosed D₀ V) (hanti : HasDomainAntichain D₀ V) (N : ℕ)
    (s t : ℝ) :
    CountsMatched N (deformedPlaced F lb ub ι V s) (deformedPlaced F lb ub ι V t) :=
  PreconnectedSpace.induction₂'
    (fun a b => CountsMatched N (deformedPlaced F lb ub ι V a) (deformedPlaced F lb ub ι V b))
    (eventually_countsMatched_deformedPlaced F hk lb ub ι hV hanti N)
    ⟨fun _ _ _ h h' => h.trans h' (show 0 < D₀.k by omega)⟩ s t

end Deformation

variable {f : Flavour}

/-- **Diffeomorphic placed diagrams have equivalent counts up to every multiplicity**, with a
domain antichain on each. -/
theorem countsMatched_of_isPointedDiffeomorphism
    (e : P.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.diagram.Surface)
    (he : P.diagram.IsPointedDiffeomorphism Q.diagram e) (hk : P.diagram.k = 1)
    (himg : IsImageSet e P.gens Q.gens) (hemb : Topology.IsEmbedding P.map)
    (hmap : Q.map ∘ e = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hP : IsClassClosed P.diagram P.gens) (hPa : HasDomainAntichain P.diagram P.gens)
    (hQ : IsClassClosed Q.diagram Q.gens) (hQa : HasDomainAntichain Q.diagram Q.gens) (N : ℕ) :
    CountsMatched N P Q := by
  obtain ⟨D, lb, ub, ι, V⟩ := P
  obtain ⟨D', lb', ub', ι', V'⟩ := Q
  dsimp only at *
  subst hlow hup
  set F := Beltrami.Deformation.ofDiffeomorph e he.1
  obtain ⟨σ₀, hσ₀, hl₀, hu₀, hw₀⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, hw₁⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one e he
    (show (Beltrami.Deformation.ofDiffeomorph e he.1).weight 1 = 1 from Real.smoothTransition.one)
  have hcl := isClassClosed_deformedSet F hP
  have hanti := fun t => hasDomainAntichain_deformedSet F hPa t
  have hembt : ∀ t, Topology.IsEmbedding (ι ∘ F.toBase t) := fun t =>
    hemb.comp (F.toBase t).toHomeomorph.isEmbedding
  have hk' : D'.k = 1 := (k_eq_of_image_range_eq e.injective he.2.2.2).trans hk
  have h₀ : CountsMatched N (⟨D, lb', ub', ι, V⟩ : PlacedSet Y)
      (deformedPlaced F lb' ub' ι V 0) := by
    obtain ⟨ν, hν, A₀, J₀, A₁, K, E, hJ₀, hK, hc⟩ := exists_tamedCount_eq_of_biholomorph
      (P := deformedPlaced F lb' ub' ι V 0) (Q := ⟨D, lb', ub', ι, V⟩)
      σ₀ hl₀ hu₀ hw₀ hk (fun h x y q hx hy => by
        have hb : symmetricMap (F.toBase 0) x.1 = y.1 := by
          rw [hx, hy, symmetricMap_mk]
          exact congrArg SymmetricProductSpace.mk (funext fun i => (hσ₀ (q i)).symm)
        show symmetricMap (F.toBase 0) x.1 ∈ Subtype.val '' V ↔ _
        rw [hb]
        exact Subtype.val_injective.mem_set_image)
      (hembt 0) (funext fun p => congrArg ι (hσ₀ p)) rfl rfl (hanti 0) hPa
    exact countsMatched_of_tamedCount_eq (P := ⟨D, lb', ub', ι, V⟩)
      (Q := deformedPlaced F lb' ub' ι V 0) hk hk hP hPa (hcl 0) (hanti 0) hK hJ₀ ν hν E.symm
      fun õ m m' a b n _ _ => by
        rw [← hc õ m m' (E.symm a) (E.symm b) n, E.apply_symm_apply, E.apply_symm_apply]
  have h₁ : CountsMatched N (deformedPlaced F lb' ub' ι V 1)
      (⟨D', lb', ub', ι', V'⟩ : PlacedSet Y) := by
    obtain ⟨ν, hν, A₀, J₀, A₁, K, E, hJ₀, hK, hc⟩ := exists_tamedCount_eq_of_biholomorph'
      (P := deformedPlaced F lb' ub' ι V 1) (Q := ⟨D', lb', ub', ι', V'⟩)
      σ₁ hl₁ hu₁ hw₁ hk (fun h x y q hx hy => by
        obtain ⟨x₀, rfl⟩ := (D.pushGenerator (F.toBase 1).symm
          (F.isOrientationPreservingOn_fromBase 1)).surjective x
        have hb : symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) = x₀.1 :=
          (symmetricHomeomorph (F.toBase 1)).apply_symm_apply x₀.1
        show symmetricMap (F.toBase 1) (symmetricMap (F.toBase 1).symm x₀.1) ∈ Subtype.val '' V ↔ _
        rw [hb, Subtype.val_injective.mem_set_image]
        refine himg h x₀ y (fun i => F.toBase 1 (q i)) ?_ (hy.trans ?_)
        · rw [← hb]
          exact (congrArg (symmetricMap (F.toBase 1)) hx).trans (symmetricMap_mk _ _)
        · exact congrArg SymmetricProductSpace.mk (funext fun i => hσ₁ _))
      (hembt 1) (funext fun p => (congrArg ι' (hσ₁ p)).trans (congrFun hmap _)) rfl rfl
      (hanti 1) hQa
    exact countsMatched_of_tamedCount_eq (P := deformedPlaced F lb' ub' ι V 1)
      (Q := ⟨D', lb', ub', ι', V'⟩) hk hk' (hcl 1) (hanti 1) hQ hQa hK hJ₀ ν hν E.symm
      fun õ m m' a b n _ _ => by
        rw [← hc õ m m' (E.symm a) (E.symm b) n, E.apply_symm_apply, E.apply_symm_apply]
  have hk0 : ∀ t, 0 < (deformedPlaced F lb' ub' ι V t).diagram.k := fun t =>
    show 0 < D.k by omega
  exact (h₀.trans (countsMatched_deformedPlaced F hk lb' ub' ι hP hPa N 0 1) (hk0 0)).trans h₁
    (hk0 1)

/-- **Diffeomorphic placed diagrams are matched in every flavour** that both sets admit. -/
theorem signedMatched_of_isPointedDiffeomorphism_of_admitsFlavour
    (e : P.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.diagram.Surface)
    (he : P.diagram.IsPointedDiffeomorphism Q.diagram e) (hk : P.diagram.k = 1)
    (himg : IsImageSet e P.gens Q.gens) (hemb : Topology.IsEmbedding P.map)
    (hmap : Q.map ∘ e = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hP : IsClassClosed P.diagram P.gens) (hPf : AdmitsFlavour P.diagram P.gens f)
    (hQ : IsClassClosed Q.diagram Q.gens) (hQf : AdmitsFlavour Q.diagram Q.gens f) :
    SignedMatched f P Q := by
  rcases hPf with hs | ⟨ha, hb⟩
  · exact signedMatched_of_isPointedDiffeomorphism e he hk himg hemb hmap hlow hup hP (Or.inl hs)
      hQ hQf
  rcases f.levels_eq with h | h | h | h
  · exact signedMatched_of_isPointedDiffeomorphism e he hk himg hemb hmap hlow hup hP
      (Or.inr ⟨ha, h⟩) hQ hQf
  · have hkQ : Q.diagram.k = 1 :=
      (k_eq_of_image_range_eq e.injective he.2.2.2).trans hk
    have := signedMatched_plus_of_countsMatched hk hkQ hP ha hQ hQf.hasDomainAntichain fun N =>
      countsMatched_of_isPointedDiffeomorphism e he hk himg hemb hmap hlow hup hP ha hQ
        hQf.hasDomainAntichain N
    unfold SignedMatched at this ⊢
    rwa [show f.levels = Flavour.plus.levels from h]
  · exact absurd (h ▸ hb) (not_bddBelow_Iio 0)
  · exact absurd (h ▸ hb) not_bddBelow_univ

end FurtherProofs.DInvariant.HeegaardFloer

end
