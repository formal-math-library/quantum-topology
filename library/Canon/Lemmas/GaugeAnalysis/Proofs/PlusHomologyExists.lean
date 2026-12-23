/-
Existence of the plus Heegaard Floer homologies over the field with two elements.
-/
import Canon.HeegaardFloer.RelativeGrading
import Canon.Lemmas.FloerAnalysis.Diag.Proofs.AdmissibleDiagramExists
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.GenericPair
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PathIndependence
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.SpinGeneratorsClosed
import Canon.Lemmas.HeegaardFloer.GenusZeroPlusDegree
import Canon.Lemmas.HeegaardFloer.Proofs.RationalGrading
import Canon.Lemmas.KnotFloer.SurgeryFormula.GradedHomology

/-!
# Plus homology exists

A closed connected oriented three-manifold has an admissible diagram.  The generators of one
`Spin^c` structure have a relative grading modulo the indeterminacy, measured along classes of
disks to a fixed generator.  The continuation map between two regular paths comes from classes of
index zero, so it carries each residue of degrees to itself and is a bijection of chains.  Hence
the plus homology of that diagram at one regular path is computed by every regular path, as a
relatively graded module, and this is the existence clause of the groups `HF⁺(Y, s)` and `HF⁺(Y)`
of Ozsváth and Szabó.  No invariance under Heegaard moves enters.

## Main results

* `GaugeAnalysis.exists_isRelativeGrading`: relative gradings exist on every `Spin^c` structure.
* `GaugeAnalysis.exists_isSpinPlusHomology`: the relatively graded `HF⁺(Y, s)` exists.
* `GaugeAnalysis.exists_isTotalPlusHomology`: the total group `HF⁺(Y)` exists.
-/

open scoped Manifold ContDiff ENNReal Polynomial
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration
open FloerAnalysis.AnalyticBridge (pointed data IsRegular)
open KnotFloer.SurgeryFormula HeegaardFloer.PolynomialHomology

noncomputable section

namespace GaugeAnalysis

section Continuation

variable {D : PointedDiagram} (A : AnalyticData D) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k) {S : Set D.Generator}
  {J₀ J₁ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
  (hJ₀ : A.IsPath J₀) (hr₀ : D.IsMinusRegular p J₀)
  (hJ₁ : A.IsPath J₁) (hr₁ : D.IsMinusRegular p J₁)
  (hanti : FlavourLevels.HasDomainAntichain D S) (hS : FlavourLevels.IsClassClosed D S)

include A hp hp' hk hJ₀ hr₀ hJ₁ hr₁ hanti hS in
/-- Continuation between two regular paths is a bijective chain map of `CF⁺` on the generators in
a closed set with a domain antichain, with coefficients from classes of index zero. -/
theorem exists_bijective_continuation :
    ∃ F : S → S → ℤ → ZMod 2, (∀ x y n, n < 0 → F x y n = 0) ∧
      FlavourLevels.convolve F (FlavourLevels.setCount D m J₁ S) =
        FlavourLevels.convolve (FlavourLevels.setCount D m J₀ S) F ∧
      Bijective (levelMap F Flavour.plus.levels) ∧
      ∀ x y n, F x y n ≠ 0 → ∃ φ : Cls D.lower D.upper x.1 y.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 0 ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n := by
  have := D.finite_generator
  have : Finite S := Subtype.finite
  obtain ⟨K, hjoin, hK, hreg⟩ := Continuation.exists_genericFamily A hp hp' hJ₀ hJ₁
  obtain ⟨wt, hwt⟩ := A.exists_weight_lt hk m hjoin hK ⊥ hanti.eq_zero
  obtain ⟨l, w, hw⟩ := A.exists_range_eq_marked
  have hN := A.mapInputs hp hp' hk m hJ₀ hr₀ hJ₁ hr₁ hjoin hK hreg hanti
  have hnn : ∀ {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)},
      A.IsPath J → ∀ (x y : Gen D.lower D.upper) (φ : Cls D.lower D.upper x y),
        (Orbits D.lower D.upper J φ).Nonempty → ∀ n,
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) φ n → 0 ≤ n := by
    rintro J hJ x y φ ⟨-, u, hu, rfl⟩ n hn
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (D.w_notMem m) hn
  have hneg : ∀ (x y : S) n, n < 0 →
      DiscLevels.pointCount (familyPoints K) (D.w m) x.1 y.1 n = 0 :=
    fun x y _ hn => hN.pointCount_of_neg _ _ hn
  refine ⟨fun x y => DiscLevels.pointCount (familyPoints K) (D.w m) x.1 y.1, hneg,
    funext fun x => funext fun y => funext fun n =>
      (hN.convolve_comm D.isCurveFamily_lower D.isCurveFamily_upper D.crosses (D.w_notMem m)
        (fun a b ha hc => (hS a b hc).1 ha)
        (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₀ hr₀ hk m hw hanti ha hb r)
        (fun a ha b hb r => A.finite_levelDisc hp hp' hJ₁ hr₁ hk m hw hanti ha hb r)
        (hnn hJ₀) (hnn hJ₁) x y n).symm, ?_, fun x y n hne => ?_⟩
  · exact FlavourLevels.bijective_levelMap_of_triangular_zero (e := Equiv.refl S) (E := wt) hneg
      (fun x => by
        rw [Equiv.refl_apply, A.pointCount_self_zero hp hp' hk m hJ₀ hr₀ hjoin hK hanti x.2]
        exact isUnit_one)
      (fun x y h => (hwt x y 0 (zero_mem _) h).imp_left And.left)
      (show BddBelow Flavour.plus.levels from bddBelow_Ici)
  · obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hne (by
      simp only [DiscLevels.pointCount]; rw [h, Nat.cast_zero])).1
    exact ⟨t.1.1, t.1.2, ht⟩

end Continuation

section Algebra

variable {B B' : Type*} {U δ : Module.End (ZMod 2) (B →₀ ZMod 2)}
  {U' δ' : Module.End (ZMod 2) (B' →₀ ZMod 2)} {gr : B → ℤ} {gr' : B' → ℤ}

/-- A bijective chain map that commutes with `U` and keeps the degrees carries the graded pieces
of the homology onto one another, whatever the degree of the differentials. -/
theorem exists_equiv_piece_of_bijective (h : Commute U δ) (h' : Commute U' δ')
    (f : (B →₀ ZMod 2) →ₗ[ZMod 2] (B' →₀ ZMod 2)) (hb : Bijective f)
    (hfd : ∀ v, f (δ v) = δ' (f v)) (hfU : ∀ v, f (U v) = U' (f v))
    (hf : KnotFloer.IsHomogeneous gr gr' 0 f) :
    ∃ Φ : polynomialHomology U δ ≃ₗ[(ZMod 2)[X]] polynomialHomology U' δ',
      ∀ k a, a ∈ homologyPiece U δ gr k ↔ Φ a ∈ homologyPiece U' δ' gr' k := by
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_of_quasiIso h h' f hfd hfU
    (fun v _ ⟨u, hu⟩ => by
      obtain ⟨u, rfl⟩ := hb.2 u
      exact ⟨u, hb.1 ((hfd u).trans hu)⟩)
    fun w hw => by
      obtain ⟨v, rfl⟩ := hb.2 w
      exact ⟨v, hb.1 (by rw [hfd, hw, map_zero]), by rw [sub_self]; exact zero_mem _⟩
  refine ⟨Φ, fun k a => ⟨fun ha => ?_, fun ha => ?_⟩⟩
  · obtain ⟨v, hv, hs, rfl⟩ := exists_of_mem_piece h ha
    rw [hΦ]
    refine cycleClass_mem_piece h' ?_
    simpa using apply_mem_supported hf hs
  · obtain ⟨w, hw, hs, hwa⟩ := exists_of_mem_piece h' ha
    obtain ⟨v, rfl⟩ := hb.2 w
    have hv : δ v = 0 := hb.1 (by rw [hfd, hw, map_zero])
    have he : a = PolynomialHomology.cycleClass h v hv := by
      apply Φ.injective
      rw [← hwa, hΦ]
    rw [he]
    refine cycleClass_mem_piece h ?_
    rw [show v = v.filter (gr · = k) from hb.1 ?_]
    · exact fun q hq => (Finset.mem_filter.1 (Finsupp.support_filter (gr · = k) v ▸ hq)).2
    · rw [← filter_apply hf, add_zero]
      exact ((Finsupp.filter_eq_self_iff (fun q => gr' q = k) _).2
        fun q hq => hs (Finsupp.mem_support_iff.2 hq)).symm

/-- Equal differentials have the same graded homology. -/
theorem hasRelativelyGradedEquiv_of_eq {G : Type*} {L : Set ℤ} {c c' : G → G → ℤ → ZMod 2}
    (h : c = c') (gr : G × L → ℤ) (d : ℕ) :
    HasRelativelyGradedEquiv (R := ZMod 2)
      (fun k : ℤ => homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c L) gr (k % d))
      (fun k : ℤ => homologyPiece (lowerLevel (ZMod 2) G L) (levelDifferential c' L) gr (k % d)) := by
  subst h
  exact ⟨LinearEquiv.refl _ _, 0, fun k a => by simp⟩

/-- Equal differentials have the same homology. -/
theorem nonempty_equiv_of_eq {G : Type*} {L : Set ℤ} {c c' : G → G → ℤ → ZMod 2} (h : c = c') :
    Nonempty (levelHomology c L ≃ₗ[(ZMod 2)[X]] levelHomology c' L) :=
  h ▸ ⟨LinearEquiv.refl _ _⟩

end Algebra

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y}

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- Without circles every class has index and multiplicity zero, so zero is a relative grading. -/
theorem isRelativeGrading_zero_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) : D.IsRelativeGrading G fun _ => 0 := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  intro x _ y _ φ μ n hμ hn
  have key := SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S) _ _ z φ
  simp [key.1 μ hμ, key.2 n hn]

omit [CompactSpace Y] [ConnectedSpace Y] in
/-- Without circles nothing is counted, whatever the path. -/
theorem levelCount_eq_of_genus_eq_zero {D : AnalyticDiagram o} (hD : D.genus = 0)
    (G : Set D.Generator) (J J' : D.StructurePath) :
    (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J (x.1 : D.SymProduct) (y.1 : D.SymProduct)) =
    (fun x y : G => levelCount SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
      D.basepoint J' (x.1 : D.SymProduct) (y.1 : D.SymProduct)) := by
  obtain ⟨g, H₁, H₂, S, ι, α, β, z, hdg, B, V, η, h₁, h₂, h₃, h₄, h₅⟩ := D
  dsimp only at hD
  subst hD
  funext x y n
  have key : ∀ K, levelCount SymmetricProductSpace.mk (range ∘ α) (range ∘ β) z K
      (x.1 : SymmetricProductSpace S (0 + 1 - 1)) (y.1 : SymmetricProductSpace S (0 + 1 - 1))
      n = 0 := fun K => by
    unfold levelCount
    split_ifs
    · rfl
    · exact finsum_eq_zero_of_forall_eq_zero fun φ => if_neg fun h =>
        one_ne_zero ((SphereDiagram.index_eq_zero_and_multiplicity_eq_zero (S := S)
          _ _ z φ).1 1 h.1)
  exact (key J).trans (key J').symm

omit [ConnectedSpace Y] in
/-- **Relative gradings exist** on the generators of every `Spin^c` structure. -/
theorem exists_isRelativeGrading (D : AnalyticDiagram o)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ M : D.Generator → ℤ, D.IsRelativeGrading (D.spinGenerators s) M := by
  classical
  obtain ⟨ha, hb, hab⟩ := RationalGrading.crossing_families D
  have hw := RationalGrading.basepoint_mem_offCurves D
  obtain ⟨hwa, hwb⟩ := notMem_of_mem_offCurves hw
  rcases (D.spinGenerators s).eq_empty_or_nonempty with h | ⟨x₀, hx₀⟩
  · exact ⟨fun _ => 0, fun x hx => absurd (h ▸ hx) (notMem_empty x)⟩
  have hval : ∀ x : D.Generator, ∃ v : ℤ, x ∈ D.spinGenerators s →
      ∃ (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        (x : D.SymProduct) x₀.1) (μ n : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n ∧
        v = μ - 2 * n := by
    intro x
    by_cases hx : x ∈ D.spinGenerators s
    · obtain ⟨φ⟩ := SpinClass.joined_of_mem_spinGenerators D hx hx₀
      obtain ⟨μ, hμ, -⟩ := DiagramClasses.existsUnique_hasClassMaslovIndex ha hb hab φ
      obtain ⟨n, hn⟩ := CLS.exists_hasClassMultiplicity hwa hwb φ
      exact ⟨_, fun _ => ⟨φ, μ, n, hμ, hn, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hx⟩
  choose M hM using hval
  refine ⟨M, fun x hx y hy φ μ n hμ hn => ?_⟩
  obtain ⟨ψx, μx, nx, hμx, hnx, ex⟩ := hM x hx
  obtain ⟨ψy, μy, ny, hμy, hny, ey⟩ := hM y hy
  obtain ⟨ψ', -, -, hdom, hind⟩ := exists_inverse_class ha hb hab x.2 x₀.2 ψx
  obtain ⟨f, hf⟩ := exists_isDomain ψx
  have hn' : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint ψ' (-nx) := by
    rw [(hf _ hw _).1 hnx]
    exact (hdom f hf _ hw _).2 rfl
  rw [Int.modEq_iff_dvd, ex, ey]
  obtain ⟨loop, hμl, hnl⟩ :
      ∃ χ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) (x : D.SymProduct) x.1,
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) χ (μ + μy + -μx) ∧
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint χ (n + ny + -nx) :=
    ⟨juxtapose (juxtapose φ ψy) ψ',
      (isMaslovIndex_juxtapose ha hb hab x.2 x₀.2 x.2
        ((isMaslovIndex_juxtapose ha hb hab x.2 y.2 x₀.2 hμ hμy _).2 rfl)
        (hind μx hμx) _).2 rfl,
      isClassMultiplicity_juxtapose hw x.2 x₀.2 x.2
        (isClassMultiplicity_juxtapose hw x.2 y.2 x₀.2 hn hny) hn'⟩
  unfold gradingIndeterminacyModel
  rw [Int.natAbs_dvd, ← Submodule.IsPrincipal.mem_iff_generator_dvd]
  exact Ideal.subset_span
    ⟨x, hx, loop, μ + μy + -μx, n + ny + -nx, hμl, hnl, by ring⟩

omit [ConnectedSpace Y] in
/-- Two regular paths of an admissible diagram have isomorphic relatively graded plus homologies
on each `Spin^c` structure. -/
theorem hasRelativelyGradedEquiv_paths {D : AnalyticDiagram o} (hA : D.IsAdmissible)
    (hd : 0 < D.genus + 1 - 1) (s : Manifold.VectorFieldClass (𝓡 3) Y)
    {J J' : D.StructurePath} (hJ : IsRegular D hd J) (hJ' : IsRegular D hd J')
    (M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M}) :
    HasRelativelyGradedEquiv (R := ZMod 2) (D.homologyDegree J .plus (D.spinGenerators s) M)
      (D.homologyDegree J' .plus (D.spinGenerators s) M) := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have := AnalyticBridge.finite_generator D
  have : Finite (D.spinGenerators s) := Subtype.finite
  obtain ⟨F, hneg, hconv, hb, hcls⟩ := exists_bijective_continuation (data D hd)
    (p := 3) (by norm_num) ENNReal.ofNat_ne_top rfl (0 : Fin 1) hJ.1 hJ.2 hJ'.1 hJ'.2
    (FlavourLevels.hasDomainAntichain_of_isAdmissible
      (AnalyticBridge.isAdmissible_pointed D hd hA) _)
    (isClassClosed_spinGenerators hd s)
  have hc := FlavourLevels.setCount_of_neg (D := pointed D hd) (0 : Fin 1) J (D.spinGenerators s)
  have hc' :=
    FlavourLevels.setCount_of_neg (D := pointed D hd) (0 : Fin 1) J' (D.spinGenerators s)
  obtain ⟨-, hcP⟩ := FlavourLevels.isSummable_hat_plus hc
  obtain ⟨-, hcP'⟩ := FlavourLevels.isSummable_hat_plus hc'
  obtain ⟨-, hFP⟩ := FlavourLevels.isSummable_hat_plus hneg
  have hfd : ∀ v, levelMap F Flavour.plus.levels (levelMap (FlavourLevels.setCount (pointed D hd)
      (0 : Fin 1) J (D.spinGenerators s)) Flavour.plus.levels v) =
      levelMap (FlavourLevels.setCount (pointed D hd) (0 : Fin 1) J' (D.spinGenerators s))
        Flavour.plus.levels (levelMap F Flavour.plus.levels v) := fun v => by
    rw [← LinearMap.comp_apply, ← LinearMap.comp_apply,
      (FlavourLevels.levelMap_comp_hat_plus hc hneg).2,
      (FlavourLevels.levelMap_comp_hat_plus hneg hc').2, hconv]
  obtain ⟨Φ, hΦ⟩ := exists_equiv_piece_of_bijective
    (gr := levelResidue (D.gradingIndeterminacy (D.spinGenerators s))
      fun x : D.spinGenerators s => M.1 x)
    (gr' := levelResidue (D.gradingIndeterminacy (D.spinGenerators s))
      fun x : D.spinGenerators s => M.1 x)
    (LinearMap.ext fun v => FlavourLevels.lowerLevel_levelMap _ hcP hc v)
    (LinearMap.ext fun v => FlavourLevels.lowerLevel_levelMap _ hcP' hc' v)
    (levelMap F Flavour.plus.levels) hb hfd
    (fun v => (FlavourLevels.lowerLevel_levelMap _ hFP hneg v).symm) (by
      intro q r hr
      obtain ⟨x, i⟩ := q
      obtain ⟨y, j⟩ := r
      rw [Finsupp.mem_support_iff, FlavourLevels.levelMap_single_apply hFP, one_mul] at hr
      obtain ⟨φ, hμ, hn⟩ := hcls x y _ hr
      have h := M.2 x.1 x.2 y.1 y.2 φ 0 ((i : ℤ) - j) hμ hn
      rw [add_zero]
      simp only [levelResidue, levelDegree]
      refine Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd ?_)
      have h' := Int.modEq_iff_dvd.1 h
      exact h'.trans (dvd_of_eq (by ring)))
  exact ⟨Φ, 0, fun k a => by rw [add_zero]; exact hΦ _ a⟩

/-- **The relatively graded plus homology exists**: for every closed connected oriented
three-manifold and every `Spin^c` structure on it some module with graded pieces is `HF⁺(Y, s)`. -/
theorem exists_isSpinPlusHomology (o : Manifold.Orientation (𝓡 3) Y)
    (s : Manifold.VectorFieldClass (𝓡 3) Y) :
    ∃ (A : ModuleCat.{0} (ZMod 2)[X]) (P : ℤ → AddSubgroup A),
      IsSpinPlusHomology o s P := by
  obtain ⟨D, hA⟩ := Diag.exists_analyticDiagram_isAdmissible o
  have hs : D.IsAdmissibleFor .plus s :=
    ⟨fun h => absurd (show (0 : ℤ) ≤ -1 from h) (by norm_num),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hA s⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have hD : D.genus = 0 := by omega
    let M : {M : D.Generator → ℤ // D.IsRelativeGrading (D.spinGenerators s) M} :=
      ⟨_, isRelativeGrading_zero_of_genus_eq_zero hD _⟩
    let J : D.StructurePath := fun _ => complexStructure D.SymProduct
    exact ⟨D.homology J .plus (D.spinGenerators s),
      D.homologyDegree J .plus (D.spinGenerators s) M, D, hs, univ, isOpen_univ, mem_univ _,
      univ, IsGδ.univ, dense_univ, fun K _ => ⟨M, hasRelativelyGradedEquiv_of_eq
        (levelCount_eq_of_genus_eq_zero hD _ J K.1) _ _⟩⟩
  · obtain ⟨M, hM⟩ := exists_isRelativeGrading D s
    obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D
      (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := AnalyticBridge.holdsForGenericPath_isRegular D hd
    exact ⟨D.homology J .plus (D.spinGenerators s),
      D.homologyDegree J .plus (D.spinGenerators s) ⟨M, hM⟩, D, hs, U, hUo, hU, G, hG, hGd,
      fun K hK => ⟨⟨M, hM⟩, hasRelativelyGradedEquiv_paths hA hd s hJ (hGP K hK) _⟩⟩

/-- **The total plus homology exists** for every closed connected oriented three-manifold. -/
theorem exists_isTotalPlusHomology (o : Manifold.Orientation (𝓡 3) Y) :
    ∃ A : ModuleCat.{0} (ZMod 2)[X], IsTotalPlusHomology o A := by
  obtain ⟨D, hA⟩ := Diag.exists_analyticDiagram_isAdmissible o
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have hD : D.genus = 0 := by omega
    let J : D.StructurePath := fun _ => complexStructure D.SymProduct
    exact ⟨D.homology J .plus univ, D, hA, univ, isOpen_univ, mem_univ _, univ, IsGδ.univ,
      dense_univ, fun K _ => nonempty_equiv_of_eq (levelCount_eq_of_genus_eq_zero hD univ K.1 J)⟩
  · have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
    obtain ⟨J, hJ⟩ := FlavourLevels.exists_path D
      (AnalyticBridge.holdsForGenericPath_isRegular D hd)
    obtain ⟨U, hUo, hU, G, hG, hGd, hGP⟩ := AnalyticBridge.holdsForGenericPath_isRegular D hd
    exact ⟨D.homology J .plus univ, D, hA, U, hUo, hU, G, hG, hGd, fun K hK =>
      (data D hd).nonempty_levelHomology_equiv_of_antichain (p := 3) (by norm_num)
        ENNReal.ofNat_ne_top rfl (0 : Fin 1) (hGP K hK).1 (hGP K hK).2 hJ.1 hJ.2
        (FlavourLevels.hasDomainAntichain_of_isAdmissible
          (AnalyticBridge.isAdmissible_pointed D hd hA) univ)
        (FlavourLevels.isClassClosed_univ _)
        (show BddBelow Flavour.plus.levels from bddBelow_Ici)⟩

end GaugeAnalysis

end
