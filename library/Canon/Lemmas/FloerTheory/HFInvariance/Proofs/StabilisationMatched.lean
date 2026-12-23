/-
Placed diagrams whose classes and discs of low multiplicity correspond are matched.
-/
import Canon.Lemmas.FloerApplications.Signs.RatioSign
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.RatioTwist
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.SignedNearby
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.SignedStages
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedContinuation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisation
import Canon.Lemmas.FloerAnalysis.CLS.DiagramRealisationOne
import Canon.Lemmas.FloerAnalysis.CLS.Periodic
import Canon.Lemmas.FloerAnalysis.Stab.SplitDiscs

/-!
# Matchings from corresponding discs

Let the regions of two placed diagrams correspond along a map of surfaces, with their classes and
the maps to the circle dual to these, and let one pair of systems give the orbits of index one and
low multiplicity at one path of each the same signs, in classes with corresponding domains.  Then
every system of the one has a partner on the other with the ratios of the pair, which keeps the
differences, and the signed counts agree up to the bound of the multiplicities.  So the placed
diagrams are matched in both orders: over the integers this is invariance under stabilisation
(Ozsváth and Szabó, *Holomorphic disks and topological invariants for closed three-manifolds*,
§10.2, with the systems of orientations of p.40 and Theorem 7.1).

## Main results

* `FloerTheory.HFInvariance.exists_loop_normalised`: loops through the basepoints or off them.
* `FloerTheory.HFInvariance.tamedCount_eq_of_levelOrbits`: equal counts from corresponding orbits.
* `FloerTheory.HFInvariance.signedMatched_of_levelOrbits`: the matchings.
-/

open scoped Manifold ContDiff Polynomial ENNReal
open Set Function Metric FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.FlavourLevels
open FloerAnalysis.Orientation (HasSignRatio IsTamedPath)
open HeegaardFloer HeegaardFloer.SignedStages

noncomputable section

namespace FloerTheory.HFInvariance

variable {D D' : PointedDiagram}

/-- A loop class of a diagram with one basepoint has one that misses the basepoint, in any class
in genus one, with the same domain up to a constant. -/
theorem exists_loop_normalised (hk : D.k = 1) {x : D.Generator}
    {φ : Cls D.lower D.upper x x} {f : D.Surface → ℤ}
    (hf : FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ f) :
    ∃ (φ' : Cls D.lower D.upper x x) (c : ℤ),
      FloerAnalysis.IsDomain (range ∘ D.lower) (range ∘ D.upper) φ' (fun q => f q + c) ∧
        ((∀ m, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ' 0) ∨
          D.genus = 1) := by
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  by_cases hd : D.d = 1
  · exact ⟨φ, 0, by simpa using hf, Or.inr (by have := D.d_add_one; omega)⟩
  let m₀ : Fin D.k := ⟨0, by omega⟩
  obtain ⟨φ', hφ'⟩ := D.exists_isDomain_of_isPeriodicDomain
    (by have := D.d_pos; omega : 2 ≤ D.d) x
    (hf.isPeriodicDomain_sub_const (fun i => (D.isClosed_circles i).1)
      (fun i => (D.isClosed_circles i).2) (B := {D.w m₀}) (n := f (D.w m₀))
      fun p hp => by rw [mem_singleton_iff.1 hp])
  refine ⟨φ', -f (D.w m₀), by simpa [← sub_eq_add_neg] using hφ', Or.inl fun m => ?_⟩
  rw [Subsingleton.elim m m₀]
  exact (hφ' _ (D.w_notMem m₀) 0).2 (sub_self _).symm

/-- The discs of one multiplicity are its orbits. -/
theorem exists_levelDisc_equiv (D : PointedDiagram) (m : Fin D.k) (J : PlusPath D)
    (x y : D.Generator) (n : ℤ) :
    ∃ E : DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n ≃ levelOrbits D m J x y n,
      ∀ t, (E t).1 = t.1.2.1 := by
  refine ⟨Equiv.ofBijective
    (fun t => ⟨t.1.2.1, t.1.1.1, t.1.1.2, t.2, t.1.2.2⟩) ⟨?_, ?_⟩, fun t => rfl⟩
  · rintro ⟨⟨⟨φ, hφ⟩, O, hO⟩, hn⟩ ⟨⟨⟨ψ, hψ⟩, O', hO'⟩, hn'⟩ h
    obtain rfl : O = O' := congrArg Subtype.val h
    obtain rfl : φ = ψ := eq_of_mem_unparametrizedModuli hO hO'
    rfl
  · rintro ⟨O, φ, hφ, hn, hO⟩
    exact ⟨⟨⟨⟨φ, hφ⟩, O, hO⟩, hn⟩, rfl⟩

/-- **Corresponding orbits with equal signs give equal counts.** -/
theorem tamedCount_eq_of_levelOrbits (õ : TamedOrientations D) (õ' : TamedOrientations D')
    (m : Fin D.k) (m' : Fin D'.k) (J : PlusPath D) (J' : PlusPath D') {S : Set D.Generator}
    {S' : Set D'.Generator} {x y : S} {x' y' : S'} {n : ℤ}
    (g : levelOrbits D m J x.1 y.1 n ≃ levelOrbits D' m' J' x'.1 y'.1 n)
    (hg : ∀ (O : levelOrbits D m J x.1 y.1 n) (φ : Cls D.lower D.upper x.1 y.1)
      (ψ : Cls D'.lower D'.upper x'.1 y'.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 → O.1 ∈ Orbits D.lower D.upper J φ →
      (g O).1 ∈ Orbits D'.lower D'.upper J' ψ →
        õ'.diskSign (x := x'.1) (y := y'.1) J' ψ (g O).1 =
          õ.diskSign (x := x.1) (y := y.1) J φ O.1) :
    tamedCount õ' m' J' S' x' y' n = tamedCount õ m J S x y n := by
  obtain ⟨E, hE⟩ := exists_levelDisc_equiv D m J x.1 y.1 n
  obtain ⟨E', hE'⟩ := exists_levelDisc_equiv D' m' J' x'.1 y'.1 n
  refine (finsum_eq_of_bijective _ ((E.trans g).trans E'.symm).bijective fun t => ?_).symm
  set t' := (E.trans g).trans E'.symm t
  have ht : (g (E t)).1 = t'.1.2.1 := by
    rw [← hE', show E' t' = g (E t) from E'.apply_symm_apply _]
  have h := hg (E t) t.1.1.1 t'.1.1.1 t.1.1.2 (by rw [hE]; exact t.1.2.2)
    (by rw [ht]; exact t'.1.2.2)
  rw [ht, hE] at h
  exact h.symm

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {f : Flavour}
  {P Q : PlacedSet Y}

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **Placed diagrams with corresponding classes, dual maps and discs are matched**, in both
orders. -/
theorem signedMatched_of_levelOrbits (hk : P.diagram.k = 1) (hk' : Q.diagram.k = 1)
    (hadm : Q.diagram.IsAdmissible) (hS : IsClassClosed P.diagram P.gens)
    (hS' : IsClassClosed Q.diagram Q.gens) (hanti : AdmitsFlavour P.diagram P.gens f)
    (hanti' : AdmitsFlavour Q.diagram Q.gens f) {N : ℕ}
    (hN : HasMultiplicityBound N P.diagram P.gens) (hN' : HasMultiplicityBound N Q.diagram Q.gens)
    (e : P.diagram.Generator ≃ Q.diagram.Generator) (he : ∀ x, x ∈ P.gens ↔ e x ∈ Q.gens)
    {h : P.diagram.Surface → Q.diagram.Surface} {U : Set P.diagram.Surface}
    (hU : IsRegionMap h U)
    (hback : ∀ (x y : P.diagram.Generator) (ψ : Cls Q.diagram.lower Q.diagram.upper (e x) (e y))
      (g : Q.diagram.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper) ψ g →
      ∃ (φ : Cls P.diagram.lower P.diagram.upper x y) (F : P.diagram.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ F ∧
          ∀ p ∈ U, g (h p) = F p + n)
    (hforth : ∀ (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y)
      (F : P.diagram.Surface → ℤ),
      FloerAnalysis.IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ F →
      ∃ (ψ : Cls Q.diagram.lower Q.diagram.upper (e x) (e y)) (g : Q.diagram.Surface → ℤ) (n : ℤ),
        FloerAnalysis.IsDomain (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper) ψ g ∧
          ∀ p ∈ U, g (h p) = F p + n)
    (hpull : ∀ (θ : C(Y, Circle)) (g : Q.diagram.Surface → ℤ) (T' : Y → ℤ)
      (F : P.diagram.Surface → ℤ) (n : ℤ),
      (∀ q ∈ offCurves (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper), T' (Q.map q) = g q) →
      (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper),
        ∀ p' ∈ connectedComponentIn (offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper))
          p, F p' = F p) →
      (∀ p ∈ U, g (h p) = F p + n) →
      HasChernPairing.IsDual Q.lowerBody Q.upperBody (fun i => Q.map ∘ Q.diagram.lower i)
        (fun i => Q.map ∘ Q.diagram.upper i) T' (fun y => (θ y : ℂ)) →
      ∃ T : Y → ℤ,
        (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper), T (P.map p) = F p) ∧
        HasChernPairing.IsDual P.lowerBody P.upperBody (fun i => P.map ∘ P.diagram.lower i)
          (fun i => P.map ∘ P.diagram.upper i) T fun y => (θ y : ℂ))
    (hpush : ∀ (θ : C(Y, Circle)) (T : Y → ℤ) (F : P.diagram.Surface → ℤ)
      (g : Q.diagram.Surface → ℤ) (x : Q.diagram.Generator)
      (ψ : Cls Q.diagram.lower Q.diagram.upper x x) (n : ℤ),
      (∀ p ∈ offCurves (range ∘ P.diagram.lower) (range ∘ P.diagram.upper), T (P.map p) = F p) →
      FloerAnalysis.IsDomain (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper) ψ g →
      (∀ p ∈ U, g (h p) = F p + n) →
      HasChernPairing.IsDual P.lowerBody P.upperBody (fun i => P.map ∘ P.diagram.lower i)
        (fun i => P.map ∘ P.diagram.upper i) T (fun y => (θ y : ℂ)) →
      ∃ (T' : Y → ℤ) (θ' : C(Y, Circle)),
        (∀ q ∈ offCurves (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper),
          T' (Q.map q) = g q) ∧
        HasChernPairing.IsDual Q.lowerBody Q.upperBody (fun i => Q.map ∘ Q.diagram.lower i)
          (fun i => Q.map ∘ Q.diagram.upper i) T' (fun y => (θ' y : ℂ)) ∧
        ∀ δ : C(Y, Circle) →* ℤˣ, δ θ' = δ θ)
    (m₀ : Fin P.diagram.k) (m₁ : Fin Q.diagram.k)
    {A₀ : AnalyticData P.diagram} {J₀ : PlusPath P.diagram} (hJ₀ : IsPlusRegular A₀ J₀)
    {A₁ : AnalyticData Q.diagram} {J₁ : PlusPath Q.diagram} (hJ₁ : IsPlusRegularUpTo A₁ J₁ N)
    (o₀ : TamedOrientations P.diagram) (o₁ : TamedOrientations Q.diagram)
    (horb : ∀ x ∈ P.gens, ∀ y ∈ P.gens, ∀ n : ℤ, 0 ≤ n → n ≤ (N : ℤ) →
      ∃ g : levelOrbits P.diagram m₀ J₀ x y n ≃ levelOrbits Q.diagram m₁ J₁ (e x) (e y) n,
        ∀ O (φ : Cls P.diagram.lower P.diagram.upper x y)
          (ψ : Cls Q.diagram.lower Q.diagram.upper (e x) (e y)),
          IsMaslovIndex (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ 1 →
          O.1 ∈ Orbits P.diagram.lower P.diagram.upper J₀ φ →
          (g O).1 ∈ Orbits Q.diagram.lower Q.diagram.upper J₁ ψ →
          o₁.diskSign (x := e x) (y := e y) J₁ ψ (g O).1 =
              o₀.diskSign (x := x) (y := y) J₀ φ O.1 ∧
            ∃ (F : P.diagram.Surface → ℤ) (G : Q.diagram.Surface → ℤ) (c : ℤ),
              FloerAnalysis.IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ F ∧
              FloerAnalysis.IsDomain (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper) ψ G ∧
                ∀ p ∈ U, G (h p) = F p + c) :
    SignedMatched f P Q ∧ SignedMatched f Q P := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have : Subsingleton (Fin P.diagram.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin Q.diagram.k) := by rw [hk']; infer_instance
  obtain ⟨K, -, hK, hKc⟩ := exists_tamedCount_eq_of_regularUpTo hk' hadm hJ₁
    (P := fun _ => True) (holdsForGenericPath_isPlusRegular A₁ |>.imp
      fun _ hG => ⟨hG.1, hG.2.1, fun _ _ => trivial⟩)
  obtain ⟨μ, hμ⟩ := exists_twist_forward hU e hback o₀ o₁
  obtain ⟨ν, hν⟩ := exists_twist_backward hU e hforth o₀ o₁
  -- related systems have the same homology
  have hiso : ∀ (õ : TamedOrientations P.diagram) (õ' : TamedOrientations Q.diagram),
      (∀ (x y : P.diagram.Generator) (φ : Cls P.diagram.lower P.diagram.upper x y)
        (ψ : Cls Q.diagram.lower Q.diagram.upper (e x) (e y)) (F : P.diagram.Surface → ℤ)
        (G : Q.diagram.Surface → ℤ) (c : ℤ),
        FloerAnalysis.IsDomain (range ∘ P.diagram.lower) (range ∘ P.diagram.upper) φ F →
        FloerAnalysis.IsDomain (range ∘ Q.diagram.lower) (range ∘ Q.diagram.upper) ψ G →
        (∀ p ∈ U, G (h p) = F p + c) → ∃ ε, HasSignRatio (x := x) (y := y) o₀ õ φ ε ∧
          HasSignRatio (x := e x) (y := e y) o₁ õ' ψ ε) →
      ∀ (A : AnalyticData P.diagram) (A' : AnalyticData Q.diagram) J J', IsPlusRegular A J →
        IsPlusRegular A' J' → ∀ m m', Nonempty (levelHomology (tamedCount õ m J P.gens) f.levels
          ≃ₗ[ℤ[X]] levelHomology (tamedCount õ' m' J' Q.gens) f.levels) := by
    intro õ õ' hrel A A' J J' hJ hJ' m m'
    obtain rfl := Subsingleton.elim m₀ m
    obtain rfl := Subsingleton.elim m₁ m'
    obtain ⟨a⟩ := nonempty_tamedHomology_equiv A hp hp' hk m₀ hJ.1 hJ.2 hJ₀.2 A₀ hJ₀.1 õ hS hanti
    obtain ⟨b⟩ := nonempty_levelHomology_equiv_of_tamedCount_eq hJ₀ hK hN hN' õ õ' m₀ m₁
      (e.subtypeEquiv he) (fun x y n h0 hn => (hKc õ' m₁ Q.gens _ _ n hn).trans (by
        obtain ⟨g, hg⟩ := horb x.1 x.2 y.1 y.2 n h0 hn
        refine tamedCount_eq_of_levelOrbits õ õ' m₀ m₁ J₀ J₁ g fun O φ ψ h1 hO hgO => ?_
        obtain ⟨hs, F, G, c, hF, hG, hFG⟩ := hg O φ ψ h1 hO hgO
        obtain ⟨ε, hε, hε'⟩ := hrel _ _ φ ψ F G c hF hG hFG
        exact (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio hε' J₁ _).trans
          ((congrArg _ hs).trans
            (FarFloer.Signs.diskSign_eq_mul_of_hasSignRatio hε J₀ _).symm))) f.levels
    obtain ⟨c⟩ := nonempty_tamedHomology_equiv A₁ hp hp' hk' m₁ hK.1 hK.2 hJ'.2 A' hJ'.1 õ'
      hS' hanti'
    exact ⟨(a.trans b).trans c⟩
  have hregP := fun A : AnalyticData P.diagram => holdsForGenericPath_isPlusRegular A
  have hregQ := fun A : AnalyticData Q.diagram => holdsForGenericPath_isPlusRegular A
  refine ⟨⟨μ, fun _ _ õ õ₂ δ hd x' hx' ψ T' θ hc hm hT' => ?_, fun A A' =>
      ⟨_, _, hregP A, hregQ A', fun J J' hJ hJ' m m' õ =>
        hiso õ (μ õ) (fun x y φ ψ F G c hF hG hFG => ?_) A A' J J' hJ hJ' m m'⟩⟩,
    ⟨ν, fun _ _ õ õ₂ δ hd x hx φ T θ hc hm hT => ?_, fun A A' =>
      ⟨_, _, hregQ A, hregP A', fun J J' hJ hJ' m m' õ' =>
        ⟨(hiso (ν õ') õ' (fun x y φ ψ F G c hF hG hFG => ?_) A' A J' J hJ' hJ m' m).some.symm⟩⟩⟩⟩
  · -- differences forward
    obtain ⟨x, rfl⟩ := e.surjective x'
    obtain ⟨g, hg⟩ := exists_isDomain ψ
    obtain ⟨φ₀, F₀, n, hF₀, hFg⟩ := hback x x ψ g hg
    obtain ⟨φ, c, hF, hcl⟩ := exists_loop_normalised hk hF₀
    have hgF : ∀ p ∈ U, g (h p) = (F₀ p + c) + (n - c) := fun p hp => by rw [hFg p hp]; ring
    obtain ⟨T, hT, hTd⟩ := hpull θ g T' _ (n - c)
      (fun q hq => (hg q hq _).1 (hm q hq))
      (fun p hp p' hp' => hF.eq_of_mem_connectedComponentIn
        (fun i => (P.diagram.isClosed_circles i).1) (fun i => (P.diagram.isClosed_circles i).2)
        hp hp') hgF hT'
    have hδ := hd x ((he x).2 hx') φ T θ hcl (fun p hp => (hF p hp _).2 (hT p hp)) hTd
    obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o₀ õ
    obtain ⟨χ₂, hχ₂, -⟩ := exists_tamedRatioCharacter o₀ õ₂
    have hε := hμ õ x x φ ψ _ g _ _ hF hg hgF (hχ x x φ)
    have hε₂ := hμ õ₂ x x φ ψ _ g _ _ hF hg hgF (hχ₂ x x φ)
    rw [hasSignRatio_tamed_unique hδ (hasSignRatio_mul (hχ x x φ) (hχ₂ x x φ))]
    exact hasSignRatio_mul hε hε₂
  · obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o₀ õ
    exact ⟨χ φ, hχ x y φ, hμ õ x y φ ψ F G c _ hF hG hFG (hχ x y φ)⟩
  · -- differences backward
    obtain ⟨F, hF⟩ := exists_isDomain φ
    obtain ⟨ψ₀, g₀, n, hg₀, hFg⟩ := hforth x x φ F hF
    obtain ⟨ψ, c, hg, hcl⟩ := exists_loop_normalised hk' hg₀
    have hgF : ∀ p ∈ U, g₀ (h p) + c = F p + (n + c) := fun p hp => by rw [hFg p hp]; ring
    obtain ⟨T', θ', hT', hT'd, hθ⟩ := hpush θ T F _ (e x) ψ (n + c)
      (fun p hp => (hF p hp _).1 (hm p hp)) hg hgF hT
    have hδ := hd (e x) ((he x).1 hx) ψ T' θ' hcl (fun q hq => (hg q hq _).2 (hT' q hq)) hT'd
    rw [hθ] at hδ
    obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o₁ õ
    obtain ⟨χ₂, hχ₂, -⟩ := exists_tamedRatioCharacter o₁ õ₂
    have hε := hν õ x x φ ψ F _ _ _ hF hg hgF (hχ _ _ ψ)
    have hε₂ := hν õ₂ x x φ ψ F _ _ _ hF hg hgF (hχ₂ _ _ ψ)
    rw [hasSignRatio_tamed_unique hδ (hasSignRatio_mul (hχ _ _ ψ) (hχ₂ _ _ ψ))]
    exact hasSignRatio_mul hε hε₂
  · obtain ⟨χ, hχ, -⟩ := exists_tamedRatioCharacter o₁ õ'
    exact ⟨χ ψ, hν õ' x y φ ψ F G c _ hF hG hFG (hχ _ _ ψ), hχ _ _ ψ⟩

end FloerTheory.HFInvariance

end
