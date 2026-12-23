/-
Lemmas only: near the complex structure the signed hat count is the sum of the signs of polygons.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.LocalSigns
import Canon.Lemmas.FloerApplications.Based.Signs.Finger.Proofs.BigonUnit

/-!
# Signed counts of polygons

Let finitely many domains be those of all hat classes between two generators that can have discs,
each of them the domain of an empty bigon or square without flat domains below.  At the complex
structure each has one orbit of discs, which is regular and so has a sign.  Near it each still
has one orbit, in the same class and with the same sign, and no other hat class has a disc.  So
every coherent system counts from the first generator to the second the sum of these signs.  The
complex structure itself need not be regular for all classes of index one.

## Main results

* `FarFloer.Sutured.polygonSign`: the sign at the complex structure of the discs with one domain.
* `FarFloer.Sutured.polygonSign_eq`: it is the unit sign of any of these discs.
* `FarFloer.Sutured.eventually_signedCount_eq_polygonSigns`: the counts nearby.
-/

open Set Metric Filter Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace FarFloer.Sutured

open Based

variable {P : BasedDiagram} (A : AnalyticData P) {x y : P.Generator}

/-- The signed count at the complex structure of the classes with domain `f`. -/
def polygonSign (o : Systems A) (x y : P.Generator) (f : P.Surface → ℤ) : ℤ :=
  ∑ᶠ ψ ∈ {ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 |
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f},
    ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ,
      o.diskSign (x := x) (y := y)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)) ψ O

/-- An orbit of discs is in one class. -/
theorem eq_of_mem_unparametrizedModuli
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {φ ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    {O : Set C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)}
    (h : O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) J (TR.lowerTorus P) (TR.upperTorus P)
      x.1 y.1 φ)
    (h' : O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) J (TR.lowerTorus P) (TR.upperTorus P)
      x.1 y.1 ψ) : φ = ψ := by
  obtain ⟨u, hu, rfl⟩ := h
  obtain ⟨v, hv, hO⟩ := h'
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq
    (show IsTranslate v u from (Set.ext_iff.1 hO u).1 (IsTranslate.refl u))
  have h₂ := translate_mem_moduliSpace hv τ
  rw [hτ] at h₂
  obtain ⟨-, hw, hc, -⟩ := hu
  obtain ⟨-, hw', hc', -⟩ := h₂
  exact hc.symm.trans hc'

include A in
/-- A polygon has one class with a disc at the complex structure. -/
theorem exists_class_of_isPolygonDomain {f : P.Surface → ℤ}
    (h : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f) :
    ∃ (ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1)
      (u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)),
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f ∧
      u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ ∧
      FloerAnalysis.TR.IsRegularDisc 4
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 u ∧
      unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ = {{v | IsTranslate u v}} ∧
      ∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f → ψ' ≠ ψ →
        unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ)
          (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
          (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ' = ∅ := by
  obtain ⟨hone, hreg⟩ := NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A
    Orientation.two_lt_four Orientation.four_ne_top
    (A.hasDiscIndex Orientation.two_lt_four Orientation.four_ne_top) h
  obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 hone
  obtain ⟨ψ, hψ, u, hu, rfl⟩ := mem_iUnion₂.1 (hO.ge (mem_singleton O))
  have hmem : ∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f →
      ∀ Q ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
        (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ', Q = {v | IsTranslate u v} :=
    fun ψ' hψ' Q hQ => hO.le (mem_iUnion₂.2 ⟨ψ', hψ', hQ⟩)
  exact ⟨ψ, u, hψ, hu, hreg ψ hψ u hu,
    eq_singleton_iff_unique_mem.2 ⟨⟨u, hu, rfl⟩, hmem ψ hψ⟩,
    fun ψ' hψ' hne => eq_empty_of_forall_notMem fun Q hQ => hne <|
      eq_of_mem_unparametrizedModuli hQ (hmem ψ' hψ' Q hQ ▸ ⟨u, hu, rfl⟩)⟩

/-- **The sign of a polygon**: that of any of its discs at the complex structure, a unit. -/
theorem polygonSign_eq (o : Systems A)
    {φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    {f : P.Surface → ℤ} (hφ : IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ 1)
    (hf : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f)
    {ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    (hψ : IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ)
      (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
      (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ) :
    polygonSign A o x y f = o.diskSign (x := x) (y := y)
        (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)) ψ
        {v | IsTranslate u v} ∧
      IsUnit (polygonSign A o x y f) := by
  set J₀ := complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)
  have hOu : {v | IsTranslate u v} ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) J₀
      (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ := ⟨u, hu, rfl⟩
  obtain ⟨ψ₁, u₁, hψ₁, hu₁, hreg, hsingle, hempty⟩ := exists_class_of_isPolygonDomain A hf
  obtain rfl : ψ = ψ₁ := by
    by_contra hne
    rw [hempty ψ hψ hne] at hOu
    exact hOu
  have hO : {v | IsTranslate u v} = {v | IsTranslate u₁ v} :=
    mem_singleton_iff.1 (hsingle ▸ hOu)
  have heq : polygonSign A o x y f =
      o.diskSign (x := x) (y := y) J₀ ψ {v | IsTranslate u v} := by
    rw [polygonSign, finsum_mem_inter_support_eq' _ _ {ψ} fun χ hχ =>
        ⟨fun hdom => by_contra fun hne => hχ (by rw [hempty χ hdom hne, finsum_mem_empty]),
          fun he => (mem_singleton_iff.1 he).symm ▸ hψ⟩,
      finsum_mem_singleton, hsingle, finsum_mem_singleton, hO]
  refine ⟨heq, heq ▸ Int.isUnit_iff.2 (diskSign_eq_one_or_of_isRegularDisc A (p := 4)
    Orientation.two_lt_four Orientation.four_ne_top (𝒥 := {J | A.IsPath J}) (fun _ h => h) o
    A.isPath_complexStructurePath ?_ (fun v hv => ?_) hOu)⟩
  · obtain ⟨ν, hν, -⟩ := TR.existsUnique_isMaslovIndex ψ
    have he : (ν : ℚ) = ((1 : ℤ) : ℚ) :=
      (P.maslovIndex_eq_measures x y hν hψ).trans (P.maslovIndex_eq_measures x y hμ hφ).symm
    exact (Int.cast_injective he) ▸ hν
  · exact (NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A Orientation.two_lt_four
      Orientation.four_ne_top (A.hasDiscIndex Orientation.two_lt_four Orientation.four_ne_top)
      hf).2 ψ hψ v hv

include A in
/-- Near the complex structure the one orbit of a polygon stays in the class of its disc `u`. -/
theorem eventually_ncard_eq_one_of_class
    {φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    {f : P.Surface → ℤ} (hφ : IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f)
    (hμ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ 1) (hf0 : ∀ m, f (P.w m) = 0)
    (hflat : Cells.HasNoFlatDomainsBelow P f)
    (hf : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f)
    {ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    (hψ : IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f)
    (hψμ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) ψ 1)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace P.Surface P.d)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin P.d → ℂ)
      (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
      (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 ψ)
    (hreg : FloerAnalysis.TR.IsRegularDisc 4
      (complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d))
      (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1 u) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d),
      (unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
        x.1 y.1 ψ).ncard = 1 ∧
      ∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f → ψ' ≠ ψ →
        unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
          x.1 y.1 ψ' = ∅ := by
  classical
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  set J₀ := complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)
  have hJ₀ : A.IsPath J₀ := A.isPath_complexStructurePath
  have hne : ∃ z z', u z ≠ u z' := CPT.not_forall_eq_of_isMaslovIndex_one
    (fun ν hν => (TR.existsUnique_isMaslovIndex ψ).unique hν hψμ)
    hu.2.choose hu.2.choose_spec.1
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  set l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d) |
    A.IsPath K}] J₀ with hldef
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
      in l, A.IsPath K := eventually_mem_nhdsWithin
  -- discs of the class of the polygon nearby
  have hsm₀ : ∀ (a b : P.Generator) (v : C(closedBall (0 : ℂ) 1,
      SymmetricProductSpace P.Surface P.d)), TR.IsDisc A ⟨J₀, hJ₀⟩ a b v →
      IsSmoothUpToBoundary 𝓘(ℝ, Fin P.d → ℂ) v ∧
        HasExponentialEnds 𝓘(ℝ, Fin P.d → ℂ) v a.1 b.1 :=
    fun a b v hv => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hv.1 hv.2
  obtain ⟨Φ, Ψ, V, W, ρ, R, hc, ξ, hξ, hsurj, hfd, -, -⟩ :=
    Persistence.exists_regular_chart A (J₀ := ⟨J₀, hJ₀⟩) hp hp' (A.hasDiscIndex hp hp') hsm₀ hu
      hne hreg hψμ
  let J' : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d) →
      EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d) :=
    fun K => if A.IsPath K then K else J₀
  have hJ' : ∀ K, A.IsPath (J' K) := fun K => by
    simp only [J']
    split_ifs with hK
    exacts [hK, hJ₀]
  have heq : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
      in l, J' K = K := hmem.mono fun K hK => if_pos hK
  have ht' : Tendsto J' l (𝓝 J₀) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr' (heq.mono fun K hK => hK.symm)
  have hexists := Persistence.eventually_nonempty_inter A (J₀ := ⟨J₀, hJ₀⟩) hp hp' hc
    (fun K => (hJ' K).1) ht' hu hξ hsurj
    (univ_mem : univ ∈ 𝓝 u)
  filter_upwards [eventually_ncard_eq_one_of_below A hφ hf0 hμ hflat hf, hexists, heq]
    with K hK ⟨v, hv, _⟩ hKeq
  rw [hKeq] at hv
  obtain ⟨O, hO⟩ := Set.ncard_eq_one.1 hK
  have hsub : ∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f →
      ∀ Q ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
        x.1 y.1 ψ', Q = O := fun ψ' hψ' Q hQ => hO.le (mem_iUnion₂.2 ⟨ψ', hψ', hQ⟩)
  have hvO : {z | IsTranslate v z} = O := hsub ψ hψ _ ⟨v, hv, rfl⟩
  refine ⟨Set.ncard_eq_one.2 ⟨O, eq_singleton_iff_unique_mem.2
    ⟨hvO ▸ ⟨v, hv, rfl⟩, hsub ψ hψ⟩⟩, fun ψ' hψ' hne' => eq_empty_of_forall_notMem fun Q hQ =>
    hne' (eq_of_mem_unparametrizedModuli hQ ?_)⟩
  exact (hsub ψ' hψ' Q hQ).symm ▸ hvO ▸ ⟨v, hv, rfl⟩

/-- **One polygon near the complex structure**: its one orbit stays in the class of the orbit at
the complex structure and keeps its sign, for every system. -/
theorem eventually_classSum_eq_polygonSign
    {φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1}
    {f : P.Surface → ℤ} (hφ : IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f)
    (hhat : IsHatClass P x y φ) (hflat : Cells.HasNoFlatDomainsBelow P f)
    (hf : IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
      IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f) :
    ∃ ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1,
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f ∧ IsHatClass P x y ψ ∧
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d),
        (∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f → ψ' ≠ ψ →
          unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
            x.1 y.1 ψ' = ∅) ∧
        ∀ o : Systems A,
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
              x.1 y.1 ψ, o.diskSign (x := x) (y := y) K ψ O = polygonSign A o x y f := by
  classical
  have hp := Orientation.two_lt_four
  have hp' := Orientation.four_ne_top
  set J₀ := complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d)
  have hJ₀ : A.IsPath J₀ := A.isPath_complexStructurePath
  have hμ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ 1 := (hhat.1 1).2 rfl
  have hf0 : ∀ m, f (P.w m) = 0 := fun m => ((hφ _ (P.w_notMem m) 0).1 ((hhat.2 m 0).2 rfl)).symm
  obtain ⟨ψ, u, hψ, hu, hreg, hsingle, -⟩ := exists_class_of_isPolygonDomain A hf
  have hψhat : IsHatClass P x y ψ := isHatClass_of_isDomain hφ hμ hf0 hψ
  have hψμ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) ψ 1 := (hψhat.1 1).2 rfl
  refine ⟨ψ, hψ, hψhat, ?_⟩
  have := A.isCountablyGenerated_nhdsWithin_isPath hJ₀
  set l := 𝓝[{K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d) |
    A.IsPath K}] J₀ with hldef
  have hmem : ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d))
      in l, A.IsPath K := eventually_mem_nhdsWithin
  have hclasses := eventually_ncard_eq_one_of_class A hφ hμ hf0 hflat hf hψ hψμ hu hreg
  -- one system for all tamed paths
  obtain ⟨F, hF⟩ := Orientation.exists_framedTori P.isCurveFamily_lower P.isCurveFamily_upper
    P.crosses (fun k => contMDiff_circle_angle (P.lower_isSmoothEmbedding k))
    fun k => contMDiff_circle_angle (P.upper_isSmoothEmbedding k)
  obtain ⟨O⟩ := Orientation.nonempty_coherentOrientation hF
    (P := {K | Orientation.IsTamedPath (TR.lowerTorus P) (TR.upperTorus P) K}) fun _ h => h
  have hsum := Signs.eventually_finsum_diskSign_eq (l := l) (J := id) (x := x) (y := y)
    (φ := ψ) O hF
    (fun _ hz => TorusChart.exists_straightening_lower A.toNearlySymmetricData hJ₀ hz)
    (fun _ hz => TorusChart.exists_straightening_upper A.toNearlySymmetricData hJ₀ hz)
    (fun v hv => (TR.eventually_class_eq hv).mono fun w hw hw' _ => hw hw')
    (isTamedPath_of_isPath hJ₀) (hmem.mono fun K hK => isTamedPath_of_isPath hK)
    (tendsto_id.mono_left nhdsWithin_le_nhds)
    (fun w hw => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ₀ hw.2.1 hw.2.2.2)
    (hmem.mono fun K hK w hw =>
      isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hK hw.2.1 hw.2.2.2)
    (fun v hv => ⟨CPT.not_forall_eq_of_isMaslovIndex_one
        (fun ν hν => (TR.existsUnique_isMaslovIndex ψ).unique hν hψμ)
        hv.2.choose hv.2.choose_spec.1,
      exists_smallChart A hJ₀ hψμ hv
        ((NICE.ncard_eq_one_and_isRegularDisc_of_isEmptyPolygon A hp hp' (A.hasDiscIndex hp hp')
          hf).2 ψ hψ v hv)⟩)
    (hsingle ▸ finite_singleton _)
    (hclasses.mono fun K hK => ⟨finite_of_ncard_ne_zero (hK.1.trans_ne one_ne_zero),
      hK.1.trans (by rw [hsingle, ncard_singleton])⟩)
  filter_upwards [hclasses, hsum, hmem] with K hK hKsum hKp
  refine ⟨hK.2, fun o => ?_⟩
  set O' : Systems A := Signs.restrictPaths O fun _ h => isTamedPath_of_isPath h
  obtain ⟨ε, hε⟩ := Orientation.exists_hasSignRatio
    (Orientation.hasFlatCharts_tori P.isCurveFamily_lower P.isCurveFamily_upper P.crosses
      (fun k => contMDiff_circle_angle (P.lower_isSmoothEmbedding k))
      fun k => contMDiff_circle_angle (P.upper_isSmoothEmbedding k))
    (Signs.hasTransports_of_tamed hF (𝒥 := {J | A.IsPath J}) fun _ h => isTamedPath_of_isPath h)
    (fun _ h => h.1) (fun _ h₀ _ h₁ => exists_joiningPath_of_isPath h₀ h₁) O' o ψ
  have hsign : ∀ J, A.IsPath J → ∀ Q,
      o.diskSign (x := x) (y := y) J ψ Q = ε * O.diskSign (x := x) (y := y) J ψ Q :=
    fun J hJ Q => (Signs.diskSign_eq_mul_of_hasSignRatio hε J Q).trans (congrArg _
      (Signs.diskSign_eq_of_sign_eq (o := O) (o' := O') (isTamedPath_of_isPath hJ) hJ
        (fun _ _ _ _ => rfl) Q))
  rw [(polygonSign_eq A o hφ hμ hf hψ hu).1]
  have hKsum' : ∑ᶠ Q ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P)
        (TR.upperTorus P) x.1 y.1 ψ, O.diskSign (x := x) (y := y) K ψ Q =
      ∑ᶠ Q ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) J₀ (TR.lowerTorus P) (TR.upperTorus P)
        x.1 y.1 ψ, O.diskSign (x := x) (y := y) J₀ ψ Q := hKsum
  simp only [hsign K hKp]
  rw [← mul_finsum_mem, hKsum', hsingle, finsum_mem_singleton]
  exact (hsign J₀ hJ₀ _).symm

/-- **The signed count near the complex structure.**  Let the finitely many domains in `E` differ
off the curves, each be a polygon domain without flat domains below of a hat class, and every hat
class with a non-negative domain have one of them.  Near the complex structure every system counts
the hat classes by the signs of these polygons. -/
theorem eventually_signedCount_eq_polygonSigns {E : Set (P.Surface → ℤ)} (hE : E.Finite)
    (hdist : ∀ f ∈ E, ∀ g ∈ E,
      EqOn f g (offCurves (range ∘ P.lower) (range ∘ P.upper)) → f = g)
    (hpoly : ∀ f ∈ E, (∃ φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1,
        IsHatClass P x y φ ∧ IsDomain (range ∘ P.lower) (range ∘ P.upper) φ f) ∧
      (IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 1 x.1 y.1 f ∨
        IsPolygonDomain (range ∘ P.lower) (range ∘ P.upper) 2 x.1 y.1 f) ∧
      Cells.HasNoFlatDomainsBelow P f)
    (hcov : ∀ φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1, IsHatClass P x y φ →
      ∀ F, IsDomain (range ∘ P.lower) (range ∘ P.upper) φ F →
      (∀ q ∈ offCurves (range ∘ P.lower) (range ∘ P.upper), 0 ≤ F q) →
      ∃ f ∈ E, EqOn F f (offCurves (range ∘ P.lower) (range ∘ P.upper))) :
    ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)) in
      𝓝[{K | A.IsPath K}] complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d),
      ∀ o : Systems A,
        o.signedCount K x y (IsHatClass P x y) = ∑ᶠ f ∈ E, polygonSign A o x y f := by
  classical
  have hone : ∀ f : E, ∃ ψ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1,
      IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ f.1 ∧ IsHatClass P x y ψ ∧
      ∀ᶠ (K : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)) in
        𝓝[{K | A.IsPath K}] complexStructurePath (d := P.d) (SymmetricProductSpace P.Surface P.d),
        (∀ ψ', IsDomain (range ∘ P.lower) (range ∘ P.upper) ψ' f.1 → ψ' ≠ ψ →
          unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
            x.1 y.1 ψ' = ∅) ∧
        ∀ o : Systems A,
          ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
              x.1 y.1 ψ, o.diskSign (x := x) (y := y) K ψ O = polygonSign A o x y f.1 := fun f => by
    obtain ⟨⟨φ, hhat, hφ⟩, hf, hflat⟩ := hpoly f.1 f.2
    exact eventually_classSum_eq_polygonSign A hφ hhat hflat hf
  choose ψ hψ hψhat hev using hone
  have : Finite E := hE
  obtain ⟨G, ⟨-, -, hV, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
  filter_upwards [eventually_all.2 hev, eventually_mem_nhdsWithin] with K hK hKp o
  have hinj : Injective ψ := fun f g hfg => Subtype.ext <| hdist f.1 f.2 g.1 g.2
    ((hψ f).eqOn (hfg ▸ hψ g))
  have honly : ∀ φ : WhitneyClass (TR.lowerTorus P) (TR.upperTorus P) x.1 y.1,
      IsHatClass P x y φ →
      (unparametrizedModuli 𝓘(ℝ, Fin P.d → ℂ) K (TR.lowerTorus P) (TR.upperTorus P)
        x.1 y.1 φ).Nonempty → φ ∈ range ψ := fun φ hφ ⟨Q, hQ⟩ => by
    obtain ⟨u, hu, -⟩ := id hQ
    obtain ⟨F, hF, hpos⟩ := exists_nonneg_isDomain (fun i => (P.isClosed_circles i).1)
      (fun i => (P.isClosed_circles i).2) A.meetsEveryRegion hV hBV hKp.2.1 hu
    obtain ⟨f, hf, hFf⟩ := hcov φ hφ F hF hpos
    refine ⟨⟨f, hf⟩, by_contra fun hne => ?_⟩
    rw [(hK ⟨f, hf⟩).1 φ (hF.congr hFf) (Ne.symm hne)] at hQ
    exact hQ
  unfold CoherentOrientation.signedCount
  rw [← finsum_mem_univ, finsum_mem_inter_support_eq' _ _ (range ψ) ?_,
    finsum_mem_range hinj, ← finsum_set_coe_eq_finsum_mem E]
  · exact finsum_congr fun f => by rw [if_pos (hψhat f)]; exact (hK f).2 o
  · intro φ hne
    refine ⟨fun _ => ?_, fun _ => mem_univ φ⟩
    simp only [mem_support] at hne
    split_ifs at hne with hhat
    · refine honly φ hhat (nonempty_iff_ne_empty.2 fun he => hne ?_)
      rw [he, finsum_mem_empty]
    · exact absurd rfl hne

end FarFloer.Sutured

end
