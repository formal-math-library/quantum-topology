/-
The ends of the triangles of each multiplicity at good paths and regular families.
-/
import Canon.Lemmas.FloerAnalysis.TRI.TriangleFredholm
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.PlusQuadruple
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.Flavours.Proofs.RegularLevels
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MINUS.Triangle.Proofs.PositiveCharts

/-!
# The triangles of each multiplicity

In an admissible diagram with one basepoint the discs and the triangles of one multiplicity at
the basepoint are finitely many: their multiplicities at the marked points form an antichain,
and the energies are bounded.  So when bounded energy gives bounded charts for classes of index
at most one, the configurations over a class of index one are finitely many, hence evenly many,
and the counts of each multiplicity have their ends at generic paths and families (Ozsváth and
Szabó, Theorem 8.12).  At regular families and one basepoint the charts are bounded as discs have
positive index and triangles index at least zero.

## Main results

* `FloerAnalysis.MultiAnalyticData.levelEnds_of_charts`: the ends at good paths and a regular
  family.
* `FloerAnalysis.FlavourLevels.hasLevelEnds`: the ends at generic paths and families.
-/

open Set Metric Filter HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis

open _root_.FloerAnalysis
open FurtherProofs.RationalSurgery

namespace MultiAnalyticData

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N}
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The discs of one multiplicity are finitely many** at a good path of an admissible diagram
with one basepoint. -/
theorem finite_levelDisc (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1) (m : Fin D.k)
    (hadm : D.IsAdmissible) (hij : i ≠ j)
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : Δ.IsGoodPath p i j hij P) (x y : D.Generator i j) (n : ℤ) :
    Finite (DiscLevels.LevelDisc (D.curve i) (D.curve j) (D.w m) P x y n) := by
  obtain ⟨l', w, hw⟩ := (Δ.pairData i j hij).exists_range_eq_marked
  have hsq := (Δ.pairData i j hij).squareInputs hp hp' hP.path hP.isMinusRegular hk hw
  exact DiscLevels.finite_of_exponent_antichain
    (T := Degeneration.Disc (D.pair i j hij).lower (D.pair i j hij).upper P x y)
    (fun t => Degeneration.exponent (D.pair i j hij).lower (D.pair i j hij).upper w t.1.1)
    (hsq.finite x y) _ fun t t' ht ht' =>
      (Δ.pairData i j hij).exponent_eq_of_le hk m hw
        (FlavourLevels.hasDomainAntichain_of_isAdmissible (hadm.pair hij) univ) trivial trivial
        t.1.2 t'.1.2 (fun a => hsq.nonneg _ _ _ ⟨_, t.2.2⟩ a)
        (fun a => hsq.nonneg _ _ _ ⟨_, t'.2.2⟩ a) ht ht'

/-- The discs of a path of the data are not negative at a basepoint. -/
theorem disc_nonneg_basepoint (m : Fin D.k) (hij : i ≠ j)
    {P : ℝ → ∀ x : SymmetricProductSpace D.Surface D.d,
      TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin D.d → ℂ) x}
    (hP : IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric P)
    (x y : D.Generator i j) (t : Degeneration.Disc (D.curve i) (D.curve j) P x y) (n : ℤ)
    (hn : IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 n) :
    0 ≤ n := by
  obtain ⟨⟨φ, hφ⟩, A, u, hu, rfl⟩ := t
  exact GLUA.isClassMultiplicity_nonneg (Δ.pairData i j hij).toNearlySymmetricData hP hu
    ((D.pair i j hij).w_notMem m) hn

variable (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l) (hp : 2 < p) (hp' : p ≠ ⊤)
  {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsGoodPath p i j hij (J i j))
  (hJjl : Δ.IsGoodPath p j l hjl (J j l)) (hJil : Δ.IsGoodPath p i l hil (J i l))
  (hfred : ∀ T, 1 ≤ T → HasTriangleFredholm (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  (hindex : ∀ T, 1 ≤ T → HasTriangleFredholmIndex (range ∘ D.curve i) (range ∘ D.curve j)
    (range ∘ D.curve l) Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T p)
  {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)

include hij hjl hil hp hp' hJij hJjl hJil hfred hindex hK

/-- **The ends of each multiplicity.**  At good paths and a regular family of an admissible
diagram with one basepoint, where bounded energy gives bounded charts for classes of index at
most one, the discs and triangles of each multiplicity at the basepoint have their ends. -/
theorem levelEnds_of_charts (hk : D.k = 1) (m : Fin D.k) (hadm : D.IsAdmissible)
    (G : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, Fin D.d → ℂ) ∞ (Fin D.d → ℂ)
      fun q : SymmetricProductSpace D.Surface D.d => TangentSpace 𝓘(ℝ, Fin D.d → ℂ) q)
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    {e : SymmetricProductSpace D.Surface D.d → W}
    (he : ∀ a b, a ≠ b → IsStripTarget (E := Fin D.d → ℂ) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve a)) e)
    (hcharts : D.HasBoundedCharts i j l G e (J i j) (J j l) (J i l) K 1) :
    MinusTriangle.LevelEnds (D.curve i) (D.curve j) (D.curve l) (D.w m) (J i j) (J j l) (J i l)
      K := by
  classical
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  obtain ⟨hreg, T, hT, hfam⟩ := id hK
  have hwa := D.w_notMem_circle' m i
  have hwb := D.w_notMem_circle' m j
  have hwc := D.w_notMem_circle' m l
  have h0 : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (ψ : D.TriClass x y v) (μ : ℤ), (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty →
      IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ → 0 ≤ μ :=
    fun _ _ _ _ _ hne hμ =>
      Δ.index_nonneg_of_mem_regular hij hjl hil hindex hK hJij.toIsRegularPath
        hJjl.toIsRegularPath hJil.toIsRegularPath hne hμ
  have htri : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l) (n : ℤ),
      Finite (MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v
        n) := by
    intro x y v n
    have hcls := Δ.finite_triangleClasses_of_charts hij hjl hil hJij.path hJjl.path hJil.path hfam
      G he hcharts hadm x y v n.toNat
    set S := {ψ : D.TriClass x y v | (∃ μ ≤ (1 : ℤ),
        IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ μ) ∧
      (triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ).Nonempty ∧
      ∀ m' k, IsTriangleMultiplicity (D.w m') ψ k → k ≤ (n.toNat : ℤ)} with hS
    have : Finite {ψ : S // IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) ψ.1 0} :=
      have := hcls.to_subtype
      Subtype.finite
    have : ∀ ψ : {ψ : S // IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) ψ.1 0}, Finite ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ.1.1) :=
      fun ψ => (Δ.finite_triangleModuli_of_charts hij hjl hil hJij.path hJjl.path hJil.path hfam
        G he hcharts (hJij.hasPositiveIndex hp hp') (hJjl.hasPositiveIndex hp hp')
        (hJil.hasPositiveIndex hp hp') h0 zero_le_one ψ.2
        (Δ.discreteTopology_triangleModuli (J := ⟨K, hfam⟩) hij hjl hil hJij.path hJjl.path
          hJil.path he hp hp' (Δ.hasTriangleCoefficients hij hjl _ _ _ T) (hfred T hT)
          (hindex T hT) hreg ψ.2)).to_subtype
    refine Finite.of_injective (β := Σ ψ : {ψ : S // IsTriangleIndex (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) ψ.1 0}, ↥(triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ.1.1))
      (fun t => ⟨⟨⟨t.1.1.1, ⟨0, zero_le_one, t.1.1.2⟩, ⟨_, t.1.2.2⟩, fun m' k hk' => ?_⟩,
        t.1.1.2⟩, t.1.2⟩) ?_
    · obtain rfl := Subsingleton.elim m' m
      exact ((existsUnique_isTriangleMultiplicity hwa hwb hwc t.1.1.1).unique hk' t.2).trans_le
        (Int.self_le_toNat n)
    · rintro ⟨⟨⟨ψ, hψ⟩, u⟩, ht⟩ ⟨⟨⟨ψ', hψ'⟩, u'⟩, ht'⟩ h
      cases h
      rfl
  have hnonneg : ∀ (x : D.Generator i j) (y : D.Generator j l) (v : D.Generator i l)
      (t : MinusTriangle.RigidTriangles (range ∘ D.curve i) (range ∘ D.curve j)
        (range ∘ D.curve l) K x.1 y.1 v.1) (n : ℤ),
      IsTriangleMultiplicity (D.w m) t.1.1 n → 0 ≤ n := fun x y v t n hn =>
    (Δ.multiplicity_nonneg_of_triangle hfam t.2.2
      (Δ.marked_finite_and_off.2 _ (Δ.w_mem m)) hn).1
  refine
    { off := fun k => ⟨hwa k, hwb k, hwc k⟩
      finite_ab := Δ.finite_levelDisc hp hp' hk m hadm hij hJij
      finite_bc := Δ.finite_levelDisc hp hp' hk m hadm hjl hJjl
      finite_ac := Δ.finite_levelDisc hp hp' hk m hadm hil hJil
      finite := htri
      nonneg_ab := Δ.disc_nonneg_basepoint m hij hJij.path
      nonneg_bc := Δ.disc_nonneg_basepoint m hjl hJjl.path
      nonneg_ac := Δ.disc_nonneg_basepoint m hil hJil.path
      nonneg := hnonneg
      even := fun x y v ψ hψ => ?_ }
  obtain ⟨n, hn, -⟩ := existsUnique_isTriangleMultiplicity hwa hwb hwc ψ
  have : Finite (D.Generator i j) := (D.pair i j hij).finite_generator
  have : Finite (D.Generator j l) := (D.pair j l hjl).finite_generator
  have : Finite (D.Generator i l) := (D.pair i l hil).finite_generator
  have hwlist : ∀ a, a ∈ Finset.Icc (0 : ℤ) n ↔ 0 ≤ a ∧ a ≤ n := fun a => Finset.mem_Icc
  -- discs and triangles of at most the multiplicity of the class
  have hd₁ : ∀ x' : D.Generator i j,
      (⋃ a ∈ Finset.Icc (0 : ℤ) n, {t : Degeneration.Disc (D.curve i) (D.curve j) (J i j) x x' |
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve j) (D.w m) t.1.1 a}).Finite :=
    fun x' => (Finset.finite_toSet _).biUnion fun a _ =>
      finite_coe_iff.1 (Δ.finite_levelDisc hp hp' hk m hadm hij hJij x x' a)
  have hd₂ : ∀ y' : D.Generator j l,
      (⋃ a ∈ Finset.Icc (0 : ℤ) n, {t : Degeneration.Disc (D.curve j) (D.curve l) (J j l) y y' |
        IsClassMultiplicity (range ∘ D.curve j) (range ∘ D.curve l) (D.w m) t.1.1 a}).Finite :=
    fun y' => (Finset.finite_toSet _).biUnion fun a _ =>
      finite_coe_iff.1 (Δ.finite_levelDisc hp hp' hk m hadm hjl hJjl y y' a)
  have hd₃ : ∀ v' : D.Generator i l,
      (⋃ a ∈ Finset.Icc (0 : ℤ) n, {t : Degeneration.Disc (D.curve i) (D.curve l) (J i l) v' v |
        IsClassMultiplicity (range ∘ D.curve i) (range ∘ D.curve l) (D.w m) t.1.1 a}).Finite :=
    fun v' => (Finset.finite_toSet _).biUnion fun a _ =>
      finite_coe_iff.1 (Δ.finite_levelDisc hp hp' hk m hadm hil hJil v' v a)
  have ht : ∀ (x' : D.Generator i j) (y' : D.Generator j l) (v' : D.Generator i l),
      (⋃ a ∈ Finset.Icc (0 : ℤ) n, {t : MinusTriangle.RigidTriangles (range ∘ D.curve i)
        (range ∘ D.curve j) (range ∘ D.curve l) K x'.1 y'.1 v'.1 |
          IsTriangleMultiplicity (D.w m) t.1.1 a}).Finite :=
    fun x' y' v' => (Finset.finite_toSet _).biUnion fun a _ =>
      finite_coe_iff.1 (htri x' y' v' a)
  have : Finite {t // MinusTriangle.glue (range ∘ D.curve i) (range ∘ D.curve j)
      (range ∘ D.curve l) (J i j) (J j l) (J i l) K x y v t = ψ} := by
    refine finite_coe_iff.2 (Set.Finite.subset (((finite_iUnion fun x' =>
      (((hd₁ x').prod (ht x' y v)).image fun q => Sum.inl (Sum.inl ⟨x', q⟩))).union
      (finite_iUnion fun y' =>
        (((hd₂ y').prod (ht x y' v)).image fun q => Sum.inl (Sum.inr ⟨y', q⟩)))).union
      (finite_iUnion fun v' => (((ht x y v').prod (hd₃ v')).image fun q => Sum.inr ⟨v', q⟩))) ?_)
    rintro ((⟨x', o, t⟩ | ⟨y', o, t⟩) | ⟨v', t, o⟩) (hglue : _ = ψ)
    · obtain ⟨a, ha, -⟩ := CLS.existsUnique_hasClassMultiplicity hwa hwb o.1.1
      obtain ⟨b, hb, -⟩ := existsUnique_isTriangleMultiplicity hwa hwb hwc t.1.1
      have e₁ : a + b = n := (existsUnique_isTriangleMultiplicity hwa hwb hwc ψ).unique
        (hglue ▸ isTriangleMultiplicity_spliceFirst hwa hwb hwc ha hb) hn
      have := Δ.disc_nonneg_basepoint m hij hJij.path x x' o a ha
      have := hnonneg x' y v t b hb
      refine Or.inl (Or.inl (mem_iUnion.2 ⟨x', (o, t), ⟨?_, ?_⟩, rfl⟩))
      · exact mem_biUnion ((hwlist a).2 ⟨by omega, by omega⟩) ha
      · exact mem_biUnion ((hwlist b).2 ⟨by omega, by omega⟩) hb
    · obtain ⟨a, ha, -⟩ := CLS.existsUnique_hasClassMultiplicity hwb hwc o.1.1
      obtain ⟨b, hb, -⟩ := existsUnique_isTriangleMultiplicity hwa hwb hwc t.1.1
      have e₁ : a + b = n := (existsUnique_isTriangleMultiplicity hwa hwb hwc ψ).unique
        (hglue ▸ isTriangleMultiplicity_spliceSecond hwa hwb hwc ha hb) hn
      have := Δ.disc_nonneg_basepoint m hjl hJjl.path y y' o a ha
      have := hnonneg x y' v t b hb
      refine Or.inl (Or.inr (mem_iUnion.2 ⟨y', (o, t), ⟨?_, ?_⟩, rfl⟩))
      · exact mem_biUnion ((hwlist a).2 ⟨by omega, by omega⟩) ha
      · exact mem_biUnion ((hwlist b).2 ⟨by omega, by omega⟩) hb
    · obtain ⟨a, ha, -⟩ := existsUnique_isTriangleMultiplicity hwa hwb hwc t.1.1
      obtain ⟨b, hb, -⟩ := CLS.existsUnique_hasClassMultiplicity hwa hwc o.1.1
      have e₁ : a + b = n := (existsUnique_isTriangleMultiplicity hwa hwb hwc ψ).unique
        (hglue ▸ isTriangleMultiplicity_spliceThird hwa hwb hwc ha hb) hn
      have := hnonneg x y v' t a ha
      have := Δ.disc_nonneg_basepoint m hil hJil.path v' v o b hb
      refine Or.inr (mem_iUnion.2 ⟨v', (t, o), ⟨?_, ?_⟩, rfl⟩)
      · exact mem_biUnion ((hwlist a).2 ⟨by omega, by omega⟩) ha
      · exact mem_biUnion ((hwlist b).2 ⟨by omega, by omega⟩) hb
  obtain ⟨C, hC⟩ := Δ.exists_energy_bound_triangle_le hij hjl hil hJij.path hJjl.path hJil.path
    hfam G hadm x y v n.toNat
  have hb : ∀ m' k', IsTriangleMultiplicity (D.w m') ψ k' → k' ≤ (n.toNat : ℤ) :=
    fun m' k' hk' => by
    obtain rfl := Subsingleton.elim m' m
    exact ((existsUnique_isTriangleMultiplicity hwa hwb hwc ψ).unique hk' hn).trans_le
      (Int.self_le_toNat n)
  exact Δ.natCast_card_glue_eq_zero hij hjl hil hp hp' hJij.toIsRegularPath hJjl.toIsRegularPath
    hJil.toIsRegularPath hfred hindex hK he hψ fun u hu => hcharts x y v (fun _ => ψ) u n.toNat C hu
      (fun _ => ⟨1, le_rfl, hψ⟩) (fun _ => hb)
      fun a => hC ψ hb (u a) (hu a)

end MultiAnalyticData

namespace FlavourLevels

/-- **The ends at generic paths and families.**  In an admissible diagram with one basepoint
the discs and triangles of each multiplicity have their ends. -/
theorem hasLevelEnds : HasLevelEnds := by
  have : Fact ((1 : ℝ≥0∞) ≤ 3) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  intro M m Δ hk hadm
  have : CompactSpace (SymmetricProductSpace M.Surface M.d) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  obtain ⟨G⟩ := exists_riemannianMetric (M := SymmetricProductSpace M.Surface M.d)
    (E := Fin M.d → ℂ)
  obtain ⟨n, e, he⟩ := Δ.exists_isStripTarget
  refine ⟨fun i j P => ∀ h : i < j, Δ.IsGoodPath 3 i j h.ne P, fun i j hij => ?_, fun J hJ => ?_⟩
  · obtain ⟨U, hU, hd, hgood⟩ := Δ.holdsForGenericPath_isGoodPath hp hp' hij.ne (hadm.pair hij.ne)
    exact ⟨U, hU, hd, fun P hP _ => hgood P hP⟩
  have hgood : ∀ i j (h : i < j), Δ.IsGoodPath 3 i j h.ne (J i j) := fun i j h => hJ i j h h
  have hfred : ∀ i j l (hij : i < j) (hjl : j < l) (T : ℝ),
      HasTriangleFredholm (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l) Δ.marked
          Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (3 : ℝ≥0∞) ∧
        HasTriangleFredholmIndex (range ∘ M.curve i) (range ∘ M.curve j) (range ∘ M.curve l)
          Δ.marked Δ.nearDiagonal Δ.metric (J i j) (J j l) (J i l) T (3 : ℝ≥0∞) :=
    fun i j l hij hjl T =>
      ⟨Δ.hasTriangleFredholm hij.ne hjl.ne (hij.trans hjl).ne (hgood i j hij).path
          (hgood j l hjl).path (hgood i l (hij.trans hjl)).path hp hp' T,
        Δ.hasTriangleFredholmIndex hij.ne hjl.ne (hij.trans hjl).ne (hgood i j hij).path
          (hgood j l hjl).path (hgood i l (hij.trans hjl)).path hp hp' T⟩
  refine ⟨fun i j l K => i < j → j < l → Δ.IsRegularFamily 3 J i j l K, fun i j l hij hjl => ?_,
    fun K _ hF _ => ?_⟩
  · intro T hT
    have hil := hij.trans hjl
    obtain ⟨hex, U, hU, hd, hUP⟩ := Δ.holdsForGenericTriangleFamily_hasRegularTriangles hij.ne
      hjl.ne hil.ne (hgood i j hij).path (hgood j l hjl).path (hgood i l hil).path hp hp'
      (fun T _ => Δ.hasTriangleCoefficients hij.ne hjl.ne _ _ _ T)
      (fun T _ => (hfred i j l hij hjl T).1) T hT
    exact ⟨hex, U, hU, hd, fun L hL _ _ => ⟨hUP L hL, T, hT, L.2⟩⟩
  have h01 : (0 : Fin 4) < 1 := by decide
  have h12 : (1 : Fin 4) < 2 := by decide
  have hreg := hF 0 1 2 h01 h12 h01 h12
  have : Subsingleton (Fin M.k) := by rw [hk]; infer_instance
  exact Δ.levelEnds_of_charts h01.ne h12.ne (h01.trans h12).ne hp hp' (hgood 0 1 h01)
    (hgood 1 2 h12) (hgood 0 2 (h01.trans h12))
    (fun T _ => (hfred 0 1 2 h01 h12 T).1)
    (fun T _ => (hfred 0 1 2 h01 h12 T).2) hreg hk m hadm G he
    (Δ.hasBoundedCharts_of_isRegularFamily m h01.ne h12.ne (h01.trans h12).ne hp hp'
      (hgood 0 1 h01).toIsRegularPath (hgood 1 2 h12).toIsRegularPath
      (hgood 0 2 (h01.trans h12)).toIsRegularPath
      (fun T _ => (hfred 0 1 2 h01 h12 T).2) hreg G he le_rfl)

end FlavourLevels

end FurtherProofs.RationalSurgery.FloerAnalysis
