/-
Limits of the discs into which a disc of the hat complex can break.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.RegularDisc
import Canon.Lemmas.FloerAnalysis.CPT.DiscChain
import Canon.Lemmas.FloerAnalysis.HAT.RelativeGrading
import Canon.Lemmas.FloerAnalysis.MINUS.Proofs.Parity.Persistence
import Canon.Lemmas.FloerAnalysis.TR.DiagramFacts
import Canon.Lemmas.FloerAnalysis.TR.RegularTranslate
import Canon.Lemmas.FurtherProofs.ContactClass.HatPerturbations.Proofs.Pieces

/-!
# Compactness in hat pieces

On a diagram with one basepoint let a set of generators be closed under classes of discs and have a
domain antichain, as on a weakly admissible diagram.  Let the non-constant discs of index at most
one in hat pieces between these generators be regular for a path of the data.  Then non-constant
discs of index at most one of nearby paths in hat pieces have, after translations, a subsequence in
one class that converges to a non-constant disc of that path.  A bubble would cover the basepoint,
which hat pieces do not, and the members of a chain are hat pieces and have index at least one.
Hence such discs are eventually regular.

## Main results

* `FurtherProofs.ContactClass.HasRegularHatSolutions.one_le`: the index is at least one.
* `FurtherProofs.ContactClass.exists_eventually_gradient_le_of_isHatPiece`: no bubbles.
* `FurtherProofs.ContactClass.exists_tendsto_translate_hat`: the compactness.
* `FurtherProofs.ContactClass.eventually_hasRegularHatSolutions`: regularity is open.
-/

open scoped Manifold ContDiff Topology NNReal ENNReal
open Set Filter Metric HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis
  FloerAnalysis.Degeneration FurtherTheory.FloerNaturality

noncomputable section

namespace FurtherProofs.ContactClass

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {J₀ : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}

/-- A class that is nowhere greater than a hat piece is one. -/
theorem IsHatPiece.of_le {z : D.Surface} {G : Set (SymmetricProductSpace D.Surface D.d)}
    {x y x' y' : D.Generator} {φ : Cls D.lower D.upper x y} {φ' : Cls D.lower D.upper x' y'}
    (h : IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z G φ)
    (hle : ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ m n,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ' m →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ n → m ≤ n) :
    IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z G φ' := by
  obtain ⟨a, ha, b, hb, ψ, hμ, hz, hψ⟩ := h
  refine ⟨a, ha, b, hb, ψ, hμ, hz, fun q hq m n hm hn => ?_⟩
  have hq' : q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun h =>
    hq (by rwa [iUnion_union_distrib])
  obtain ⟨r, hr, -⟩ := existsUnique_mult φ hq'
  exact (hle q hq' m r hm hr).trans (hψ q hq r n hr hn)

/-- **The index is at least one** at the non-constant discs in hat pieces. -/
theorem HasRegularHatSolutions.one_le {z : D.Surface}
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J₀)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ₀ : A.IsPath J₀) {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S)
    {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ)
    (hφ : IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) φ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 φ) (hne : ∃ c c', u c ≠ u c') : 1 ≤ μ := by
  by_contra hlt
  obtain ⟨_, _, _, _, _, _, -, _, -, -, -, -, h⟩ := Persistence.exists_regular_chart A
    (J₀ := ⟨J₀, hJ₀⟩) hp hp' (A.hasDiscIndex hp hp')
    (fun a b v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hv.1 hv.2) hu hne
    (hreg x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ φ μ (by omega) hμ hφ u hu hne) hμ
  exact hlt h

/-- **Limits in hat pieces.**  Whitney discs of a hat piece of index at most one with a subsequence
that converges to a chain of discs of `J₀` have translates of a subsequence converging to one
non-constant disc of `J₀`, unless their class has multiplicity zero everywhere. -/
theorem exists_tendsto_translate_of_isHatPiece {z : D.Surface}
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) p J₀)
    (hp : 2 < p) (hp' : p ≠ ⊤) (hJ₀ : A.IsPath J₀)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    {x y : D.Generator} (hx : x ∈ S) {φ : Cls D.lower D.upper x y} {μ : ℤ}
    (hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ) (hμ1 : μ ≤ 1)
    (hpc : IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) φ)
    {Y : Type*} [MetricSpace Y] {e : SymmetricProductSpace D.Surface D.d → Y}
    (he : Topology.IsEmbedding e)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hW : ∀ n, IsWhitneyDisk (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 (u n))
    (hφ : ∀ n, (Quot.mk _ ⟨u n, hW n⟩ : Cls D.lower D.upper x y) = φ)
    (h : HasChainSubseq (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) e J₀ u) :
    (∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper),
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q φ 0) ∨
    ∃ (σ : ℕ → ℕ) (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ ∧ (∃ c c', v₀ c ≠ v₀ c') ∧ (∀ n, IsTranslate (u (σ n)) (v n)) ∧
      Tendsto v atTop (𝓝 v₀) := by
  have : CompactSpace (SymmetricProductSpace D.Surface D.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨P⟩ : Nonempty (CPT.ShortPaths (torus (range ∘ D.lower)) (torus (range ∘ D.upper))) :=
    CPT.nonempty_shortPaths SymmetricProductSpace.isOpenQuotientMap_mk.continuous
      (fun p p' => (SymmetricProductSpace.mk_eq_mk_iff p p').1) D.isCurveFamily_lower
      D.isCurveFamily_upper
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain ⟨σ, hσ, m, p, v, c, hp₀, rfl, rfl, hv, hlim⟩ := h.exists_discs he hJ₀.1 hW
  choose ψ hψ using fun i => (hv i).1
  choose hWv hclass hholv using fun i => (hψ i).2
  match m with
  | 0 =>
    left
    intro q hq
    obtain ⟨n, hn⟩ := (hlim.eventually_classEquiv_eq P he.continuous he.injective hp₀
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    rw [hφ, Path.concat_zero, Path.Homotopic.Quotient.mk_refl] at hn
    obtain ⟨f, hf⟩ := exists_isDomain φ
    have h1 := (hf q hq _).2 rfl
    have h2 := isClassMultiplicity_juxtapose hq (hp₀ 0) (hp₀ 0) (hp₀ 0) h1 h1
    obtain rfl := (Equiv.eq_symm_apply _).2 hn
    rw [(juxtapose_refl (hp₀ 0) (hp₀ 0) _).1] at h2
    have h3 := (hf q hq _).1 h2
    rwa [show f q = 0 by omega] at h1
  | m + 1 =>
    right
    obtain ⟨n, hn⟩ := (hlim.eventually_eq_juxtaposeChain P he.continuous he.injective hp₀
      (fun n => ⟨_, hW (σ n)⟩) fun i => ⟨v i, hWv i⟩).exists
    have hchain : φ = GLUA.juxtaposeChain p ψ := (hφ (σ n)).symm.trans (hn.trans
      (congrArg (GLUA.juxtaposeChain p) (funext hclass)))
    have hmem : ∀ j, (⟨p j, hp₀ j⟩ : D.Generator) ∈ S := fun j => by
      induction j using Fin.induction with
      | zero => exact hx
      | succ j hj => exact hS _ hj _ ⟨ψ j⟩
    -- every member is a hat piece
    have hpc' : ∀ i, IsHatPiece (range ∘ D.lower) (range ∘ D.upper) z (Subtype.val '' S) (ψ i) := by
      refine fun i => hpc.of_le (x' := ⟨p i.castSucc, hp₀ _⟩) (y' := ⟨p i.succ, hp₀ _⟩)
        fun q hq a b ha hb => ?_
      choose r hr hru using fun j => existsUnique_mult (x := ⟨p j.castSucc, hp₀ _⟩)
        (y := ⟨p (Fin.succ j), hp₀ _⟩) (ψ j) hq
      have h1 := GLUA.isClassMultiplicity_juxtaposeChain hq hp₀ hr
      rw [hru i a ha, (existsUnique_mult (x := ⟨p 0, hp₀ _⟩) (y := ⟨p (Fin.last _), hp₀ _⟩) φ
        hq).unique hb (hchain ▸ h1)]
      exact Finset.single_le_sum (f := r) (fun j _ => GLUA.isClassMultiplicity_nonneg
        A.toNearlySymmetricData hJ₀ (hψ j) hq (hr j)) (Finset.mem_univ i)
    -- so every member has index at least one, and there is only one
    choose ν hν _ using fun i => TR.existsUnique_isMaslovIndex (x := ⟨p i.castSucc, hp₀ _⟩)
      (y := ⟨p i.succ, hp₀ _⟩) (ψ i)
    have hsum : ∑ i, ν i = μ := (TR.existsUnique_isMaslovIndex (x := ⟨p 0, hp₀ _⟩)
      (y := ⟨p (Fin.last _), hp₀ _⟩) φ).unique (hchain ▸ GLUA.isMaslovIndex_juxtaposeChain
        D.isCurveFamily_lower D.isCurveFamily_upper D.crosses hp₀ hν) hμ
    have hle : ((Fintype.card (Fin (m + 1)) : ℕ) : ℤ) ≤ ∑ i, ν i := by
      simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ =>
        hreg.one_le hp hp' hJ₀ (hmem i.castSucc) (hmem i.succ) (hν i) (hpc' i) (hψ i) (hv i).2
    obtain rfl : m = 0 := by
      rw [Fintype.card_fin, hsum] at hle
      omega
    exact ⟨σ, fun n => translate (c n 0) (u (σ n)), v 0, hσ, hchain ▸ hψ 0, (hv 0).2,
      fun n => isTranslate_comp_diskTranslation _ (abs_shiftParam_lt _),
      hlim.tendsto_translate he.isInducing⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {R : E → Type*}
  [∀ a, TopologicalSpace (R a)] [∀ a, ChartedSpace ℂ (R a)] [∀ a, RiemannSurface (R a)]
  [∀ a, Nonempty (R a)] {h : ∀ a, D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ R a}
  {Φ : ∀ a, SymmetricProductSpace D.Surface D.d ≃ₘ^∞⟮𝓘(ℝ, Fin D.d → ℂ),
    𝓘(ℝ, Fin D.d → ℂ)⟯ SymmetricProductSpace (R a) D.d}
  {g' : ∀ a, Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
    fun x : R a => TangentSpace 𝓘(ℝ, ℂ) x}
  {U : Set E} {W : Set (SymmetricProductSpace D.Surface D.d)} {ι : Type*} {τ : ι → E}
  {J : ι → EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)} {a₀ : E}
  {l : Filter ι} [l.IsCountablyGenerated]

/-- **No bubbles.**  For nearby paths the discs in hat pieces with one exponent at the marked points
have, eventually, one bound on their gradient. -/
theorem exists_eventually_gradient_le_of_isHatPiece (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (m : Fin D.k)
    {G : Set (SymmetricProductSpace D.Surface D.d)} {r : ℕ} {w : Fin r → D.Surface}
    (hw : range w = A.marked) {N : ℕ}
    {e : SymmetricProductSpace D.Surface D.d → EuclideanSpace ℝ (Fin N)}
    (T : IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.upper)) (torus (range ∘ D.lower)) e)
    (x y : D.Generator) (k : Fin r →₀ ℕ) :
    ∃ C : ℝ, ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x y,
      IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) G φ →
      exponent D.lower D.upper w φ = k →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 φ,
      ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ),
        ‖fderivWithin ℝ (e ∘ stripForm u) (Icc (0 : ℝ) 1 ×ˢ univ) z‖ ≤ C := by
  have : Subsingleton (Fin D.k) := by
    rw [hk]
    infer_instance
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨b, hb⟩ := l.exists_antitone_basis
  by_contra! hcon
  have hcon' := fun n : ℕ => ((hcon n).and_eventually ((eventually_of_mem (hb.mem n)
    fun _ hq => hq).and (hC.and (H.isSmooth.and ((H.eventually_nonneg_domain hF hWV).and
      H.eq_pullback))))).exists
  choose i hi hib hiC his hin hiV using hcon'
  choose φ hφ hexp u hu P hP hbig using hi
  have hit : Tendsto i atTop l := hb.tendsto hib
  have hoff := A.mem_offCurves_of_range_eq hw
  have hnn : ∀ n j a, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w j) (φ n) a →
      0 ≤ a := fun n j a ha => by
    obtain ⟨f, hf, hf0⟩ := hin n x y (φ n) (u n) (hu n)
    exact (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
  have hdom : ∀ n, ∀ q ∈ offCurves (range ∘ D.lower) (range ∘ D.upper), ∀ a,
      IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ n) a ↔
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) q (φ 0) a := fun n =>
    A.multiplicity_congr_of_exponent hw (hnn n) (hnn 0) ((hexp n).trans (hexp 0).symm)
  obtain ⟨V, V', hV, hV'⟩ := D.exists_dual_circleMaps m
  obtain ⟨q, v, χ, ψ, c, -, -, hv, hc, hsum⟩ := A.exists_bubbled_chain_domain_of_pullbacks hF
    hWV hJ₀ T m hV hV' (H.tendsto_param.comp hit) (H.tendsto_path.comp hit)
    hiV hu (fun n => (his n x y _ _ (hu n)).1) hdom (B := C * ((∑ j, k j : ℕ) : ℝ≥0))
    (fun n => by
      refine (hiC n x y (φ n) (u n) (hu n) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := exponent_apply hoff (φ := φ n) ha
      rw [hexp n] at h1
      have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
        (Finset.mem_univ j)
      have h3 := hnn n j a ha
      omega)
    hP (tendsto_atTop_mono (fun n => (hbig n).le) tendsto_natCast_atTop_atTop)
  -- the bubble covers the basepoint
  obtain ⟨n, hn, hφn⟩ := hsum _ (D.w_notMem m)
  have hn0 : 0 ≤ ∑ j, n j := Finset.sum_nonneg fun j _ =>
    GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ₀ (hv j).1 (D.w_notMem m) (hn j)
  obtain ⟨_, _, _, _, χ', -, hz, hle⟩ := hφ 0
  have := hle (D.w m) (fun h => D.w_notMem m (by rwa [iUnion_union_distrib] at h)) _ _ hφn hz
  omega

/-- **Compactness for one domain.**  Non-constant discs of index at most one of nearby paths in hat
pieces with one exponent at the marked points have translates of a subsequence in one class that
converge to a non-constant disc. -/
theorem exists_tendsto_translate_hat_of_exponent (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) p
      J₀) {r : ℕ} {w : Fin r → D.Surface} (hw : range w = A.marked) {x y : D.Generator} (hx : x ∈ S)
    {k : Fin r →₀ ℕ} {i : ℕ → ι} (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y}
    {μ : ℕ → ℤ} (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n))
    (hμ1 : ∀ n, μ n ≤ 1)
    (hφ : ∀ n, IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) (φ n))
    (hexp : ∀ n, exponent D.lower D.upper w (φ n) = k)
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  obtain ⟨N, e, T⟩ := A.exists_isStripTarget
  obtain ⟨C, hC⟩ := H.exists_eventually_dirichlet hF hWV hJ₀ T.contMDiff
  obtain ⟨B, hB'⟩ := exists_eventually_gradient_le_of_isHatPiece H hF hWV hJ₀ hk m
    (G := Subtype.val '' S) hw T x y k
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hi.eventually (hC.and (hB'.and (H.isSmooth.and
    (H.eventually_nonneg_domain hF hWV)))))
  have hoff := A.mem_offCurves_of_range_eq hw
  have hB : ∀ n, dirichletIntegral (e ∘ stripForm (u (n + K))) univ ≤
      ENNReal.ofReal (C * ((∑ j, k j : ℕ) : ℝ≥0)) := fun n => by
    obtain ⟨hC', -, -, hnn⟩ := hK (n + K) le_add_self
    obtain ⟨f, hf, hf0⟩ := hnn x y _ _ (hu (n + K))
    refine (hC' x y _ _ (hu (n + K)) (∑ j, k j) fun z hz a ha => ?_).trans_eq (by simp)
    obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
    have h1 := exponent_apply hoff (φ := φ (n + K)) ha
    rw [hexp] at h1
    have h2 := Finset.single_le_sum (f := fun j => k j) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ j)
    have h3 := (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j)
    omega
  have hsm := fun n => (hK (n + K) le_add_self).2.2.1 x y _ _ (hu (n + K))
  have hsmall : ∀ η > (0 : ℝ), ∃ r > (0 : ℝ), ∀ n, ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ (univ : Set ℝ), ∀ s ≤ r,
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (e ∘ stripForm (u (n + K))) w‖ ^ 2) ≤ ENNReal.ofReal η :=
    fun η hη => by
      obtain ⟨r, hr, hrs⟩ := Persistence.exists_radius_small_energy_of_gradient_bound
        (W := EuclideanSpace ℝ (Fin N)) B hη
      exact ⟨r, hr, fun n z _ => hrs _ ((hK (n + K) le_add_self).2.1 _ (hφ _) (hexp _) _
        (hu (n + K))) z⟩
  have hiK : Tendsto (fun n => i (n + K)) atTop l := hi.comp (tendsto_add_atTop_nat K)
  -- a subsequence in one class
  obtain ⟨σ, hσ, ψ, hψ⟩ := Persistence.exists_subseq_class_eq A (J₀ := ⟨J₀, hJ₀⟩) T
    (J := fun n => J (i (n + K))) (H.tendsto_path.comp hiK) (φ := fun n => φ (n + K))
    (u := fun n => u (n + K)) (fun n => hu _) (fun n => (hsm n).1) hB
    fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall hr.2⟩
  obtain ⟨L, hL⟩ := eventually_atTop.1 hψ
  set ρ : ℕ → ℕ := fun n => σ (n + L)
  have hρ : Tendsto ρ atTop atTop := hσ.tendsto_atTop.comp (tendsto_add_atTop_nat L)
  have hφρ : ∀ n, φ (ρ n + K) = ψ := fun n => hL _ le_add_self
  have hμψ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ (μ (ρ 0 + K)) := hφρ 0 ▸ hμ _
  have huρ : ∀ n, u (ρ n + K) ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i (ρ n + K)))
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => hφρ n ▸ hu _
  have hchain := Persistence.hasChainSubseq A.toNearlySymmetricData hJ₀
    (J := fun n => J (i (ρ n + K))) (fun n => (hu _).1) (H.tendsto_path.comp (hiK.comp hρ)) T
    (u := fun n => u (ρ n + K)) (fun n => (huρ n).2.choose) (fun n => (huρ n).2.choose_spec.2)
    (fun n => (hsm (ρ n)).1)
    (fun η hη => (hsmall η hη).imp fun r hr => ⟨hr.1, Eventually.of_forall fun n => hr.2 (ρ n)⟩)
    fun n => hB (ρ n)
  rcases exists_tendsto_translate_of_isHatPiece hreg hp hp' hJ₀ hS hx hμψ (hμ1 _) (hφρ 0 ▸ hφ _)
    T.isClosedEmbedding.isEmbedding (fun n => (huρ n).2.choose)
    (fun n => (huρ n).2.choose_spec.1) hchain with hzero | ⟨σ', v, v₀, hσ', hv₀, hne₀, hv, hlim⟩
  · -- a disc without multiplicities is constant
    obtain ⟨f, hf⟩ := exists_isDomain ψ
    have h0 := (hK (ρ 0 + K) le_add_self).1 x y _ _ (huρ 0) 0 fun z hz a ha => by
      obtain ⟨j, rfl⟩ : z ∈ range w := hw.symm ▸ hz
      have h1 := (hf _ (hoff j) a).1 ha
      have h2 := (hf _ (hoff j) 0).1 (hzero _ (hoff j))
      omega
    rw [Nat.cast_zero, mul_zero, ENNReal.ofReal_zero, nonpos_iff_eq_zero] at h0
    have hconst := D.eq_const_of_dirichletIntegral_eq_zero T (huρ 0) (hsm _).1 h0
    obtain ⟨z, z', hz⟩ := hne (ρ 0 + K)
    exact absurd ((hconst z).trans (hconst z').symm) hz
  · exact ⟨fun n => σ (σ' n + L) + K, ψ, v, v₀, fun a b hab =>
      Nat.add_lt_add_right (hσ (Nat.add_lt_add_right (hσ' hab) L)) K, fun n => hφρ (σ' n), hv₀,
      hne₀, hv, hlim⟩

/-- **Compactness in hat pieces.**  Non-constant discs of index at most one of nearby paths in hat
pieces between two generators of `S` have translates of a subsequence in one class that converge to
a non-constant disc. -/
theorem exists_tendsto_translate_hat (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) p
      J₀) (hanti : FlavourLevels.HasDomainAntichain D S) {x y : D.Generator} (hx : x ∈ S)
    {i : ℕ → ι} (hi : Tendsto i atTop l) {φ : ℕ → Cls D.lower D.upper x y} {μ : ℕ → ℤ}
    (hμ : ∀ n, IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) (φ n) (μ n)) (hμ1 : ∀ n, μ n ≤ 1)
    (hφ : ∀ n, IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) (φ n))
    {u : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
    (hu : ∀ n, u n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i n)) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 (φ n)) (hne : ∀ n, ∃ z z', u n z ≠ u n z') :
    ∃ (σ : ℕ → ℕ) (ψ : Cls D.lower D.upper x y)
      (v : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
      (v₀ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)), StrictMono σ ∧
      (∀ n, φ (σ n) = ψ) ∧ v₀ ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J₀ (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1 y.1 ψ ∧ (∃ z z', v₀ z ≠ v₀ z') ∧
      (∀ n, IsTranslate (u (σ n)) (v n)) ∧ Tendsto v atTop (𝓝 v₀) := by
  obtain ⟨r, w, hw⟩ := A.exists_range_eq_marked
  have hoff := A.mem_offCurves_of_range_eq hw
  have hmem : ∀ᶠ n in atTop, exponent D.lower D.upper w (φ n) ∈
      {k | ∃ φ : Cls D.lower D.upper x y,
        IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) φ ∧
        (∀ i r, IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) φ r → 0 ≤ r) ∧
        exponent D.lower D.upper w φ = k} := by
    filter_upwards [hi.eventually (H.eventually_nonneg_domain hF hWV)] with n hn
    obtain ⟨f, hf, hf0⟩ := hn x y _ _ (hu n)
    exact ⟨φ n, hφ n, fun j a ha => (hf _ (hoff j) a).1 ha ▸ hf0 _ (hoff j), rfl⟩
  obtain ⟨k, hk'⟩ : ∃ k, ∃ᶠ n in atTop, exponent D.lower D.upper w (φ n) = k := by
    by_contra! hcon
    obtain ⟨n, hn, hn'⟩ := (hmem.and ((finite_exponent_isHatPiece hk m hanti hw x
      y).eventually_all.2 fun k _ => hcon k)).exists
    exact hn' _ hn rfl
  obtain ⟨ρ, hρ, hρk⟩ := extraction_of_frequently_atTop hk'
  obtain ⟨σ, ψ, v, v₀, hσ, h⟩ := exists_tendsto_translate_hat_of_exponent H hF hWV hJ₀ hk m hp hp'
    hS hreg hw hx (hi.comp hρ.tendsto_atTop) (fun n => hμ (ρ n)) (fun n => hμ1 _)
    (fun n => hφ (ρ n)) hρk (fun n => hu (ρ n)) fun n => hne _
  exact ⟨ρ ∘ σ, ψ, v, v₀, hρ.comp hσ, h⟩

/-- **Regularity in hat pieces is open.**  For nearby paths the non-constant discs of index at most
one in hat pieces between generators of `S` are eventually regular, all classes at once. -/
theorem eventually_hasRegularHatSolutions (H : IsNearbyPaths A Φ τ J a₀ J₀ l)
    (hF : IsTrivialisedFamily h Φ A.metric g' U a₀ W) (hWV : W ⊆ A.nearDiagonal)
    (hJ₀ : A.IsPath J₀) (hk : D.k = 1) (m : Fin D.k) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
    (hreg : HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) p
      J₀) (hanti : FlavourLevels.HasDomainAntichain D S) :
    ∀ᶠ i in l, HasRegularHatSolutions (range ∘ D.lower) (range ∘ D.upper) (D.w m)
      (Subtype.val '' S) p (J i) := by
  have := D.finite_generator
  suffices h : ∀ x : ↥S, ∀ y : ↥S, ∀ᶠ i in l, ∀ φ : Cls D.lower D.upper x.1 y.1, ∀ μ ≤ (1 : ℤ),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
      IsHatPiece (range ∘ D.lower) (range ∘ D.upper) (D.w m) (Subtype.val '' S) φ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J i) (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) x.1.1 y.1.1 φ, (∃ z z', u z ≠ u z') →
        TR.IsRegularDisc p (J i) (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1.1 y.1.1
          u by
    filter_upwards [eventually_all.2 fun x => eventually_all.2 (h x)] with i hi
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hi ⟨x, hx⟩ ⟨y, hy⟩
  rintro ⟨x, hx⟩ ⟨y, hy⟩
  by_contra hnot
  obtain ⟨i, hi, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  push Not at hbad
  choose φ μ hμ1 hμ hφ u hu hne hirr using hbad
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, hne₀, hv, hlim⟩ :=
    exists_tendsto_translate_hat H hF hWV hJ₀ hk m hp hp' hS hreg hanti hx hi hμ hμ1 hφ hu hne
  have hiσ : Tendsto (fun n => i (σ n)) atTop l := hi.comp hσ.tendsto_atTop
  have hvn : ∀ n, v n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (J (i (σ n))) (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => by
    obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hv n)
    exact ht ▸ translate_mem_moduliSpace (hψ n ▸ hu (σ n)) t
  obtain ⟨n, hn⟩ := (eventually_isRegularDisc_of_tendsto (A := A) (J₀ := ⟨J₀, hJ₀⟩)
    (J := fun n => J (i (σ n))) hp hp' (A.hasDiscIndex hp hp') (fun n => (hu _).1)
    (H.tendsto_path.comp hiσ) ⟨hv₀.2.choose, hv₀.2.choose_spec.2⟩
    (hreg x.1 ⟨x, hx, rfl⟩ y.1 ⟨y, hy, rfl⟩ ψ _ (hμ1 _) (hψ 0 ▸ hμ (σ 0)) (hψ 0 ▸ hφ (σ 0)) v₀ hv₀
      hne₀) hlim
    ((hiσ.eventually H.isSmooth).mono fun n hn =>
      ⟨(hvn n).2.choose, (hvn n).2.choose_spec.2, hn x y ψ _ (hvn n)⟩)).exists
  obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hv n)
  exact hirr _ ((TR.isRegularDisc_translate_iff t).1 (ht ▸ hn))

end FurtherProofs.ContactClass
