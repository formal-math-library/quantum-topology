/-
Lemmas only: regular paths and signed counts of discs along a biholomorphism of surfaces.
-/
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.PushedSigns
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.PushedTamed
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.TamedBridge
import Canon.Lemmas.FloerAnalysis.MINUS.Transport
import Canon.Lemmas.HeegaardFloer.Conjugation.RegularPaths

/-!
# Signed counts along a biholomorphism

Let a biholomorphism of surfaces carry the circles of a pointed diagram to those of another.  A
path of structures that it carries to a second one is regular when the other is, and a coherent
system of orientations for the second diagram gives one for the first with the same signed counts
of discs, for any data of the two diagrams.

## Main results

* `FurtherProofs.ContactClass.exists_carriedGenerators`: the bijection of the generators.
* `FurtherProofs.ContactClass.isMinusRegular_of_intertwinesPaths`: regular paths.
* `FurtherProofs.ContactClass.exists_carriedSystem`: the system.
* `FurtherProofs.ContactClass.count_eq_weightCount`: signed counts as weighted counts of discs.
-/

open scoped Manifold ContDiff ENNReal
open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
open HeegaardFloer.ModuliTransport HeegaardFloer.Conjugation

noncomputable section

namespace FurtherProofs.ContactClass

section Path

variable {S S' : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}

/-- The carried path is the image of the path, over `[0, 1]`. -/
theorem pullbackPath_eqOn (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S' d)}
    (h : IntertwinesPaths σ J K) :
    EqOn (pullbackPath (realDiffeomorph (Transport.symMap (d := d) σ)).symm J) K (Icc 0 1) := by
  set Φ := realDiffeomorph (Transport.symMap (d := d) σ)
  obtain ⟨F, hF, hFJ⟩ := h
  obtain rfl : F = Φ := funext fun x => Carries.unique (hF x) (by
    obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
    exact ⟨p, Equiv.refl _, rfl, (Transport.symMap_mk σ p).symm⟩)
  intro s hs
  funext y
  obtain ⟨x, rfl⟩ := Φ.surjective y
  refine ContinuousLinearMap.ext fun w => ?_
  obtain ⟨v, rfl⟩ := mfderiv_surjective Φ x w
  exact ((intertwines_pullbackPath Φ.symm J).symm s x v).symm.trans (hFJ s hs x v)

end Path

variable {P Q : PointedDiagram}

/-- A biholomorphism that carries circles to circles is between diagrams with as many of them. -/
theorem d_eq_of_range_eq (σ : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface)
    (hl : range (fun i => range (σ ∘ P.lower i)) = range (range ∘ Q.lower)) : Q.d = P.d := by
  obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
    (f := fun i => range (σ ∘ P.lower i)) (fun i i' hii' =>
      Transport.injective_range_of_disjoint P.lower_disjoint
        ((show Injective (⇑σ) from σ.injective).image_injective (by
          simpa only [range_comp] using hii')))
    (Transport.injective_range_of_disjoint Q.lower_disjoint) hl
  exact Fin.equiv_iff_eq.1 ⟨τ⟩

/-- A biholomorphism that carries circles to circles carries generators to generators. -/
theorem exists_carriedGenerators (σ : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface)
    (hl : range (fun i => range (σ ∘ P.lower i)) = range (range ∘ Q.lower))
    (hu : range (fun i => range (σ ∘ P.upper i)) = range (range ∘ Q.upper)) :
    ∃ E : P.Generator ≃ Q.Generator, ∀ x, Carries σ x.1 (E x).1 := by
  have hdd := d_eq_of_range_eq σ hl
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  dsimp only at *
  subst hdd
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq σ.injective P.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq σ.injective P.upper_disjoint hud' hu
  refine ⟨Transport.generatorMap ha hb, fun x => ?_⟩
  obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
  exact ⟨q, Equiv.refl _, hq, (Transport.symMap_mk σ q).symm.trans (congrArg _ hq)⟩

/-- **The image of a regular path is regular.** -/
theorem isMinusRegular_of_intertwinesPaths {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (σ : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface)
    (hl : range (fun i => range (σ ∘ P.lower i)) = range (range ∘ Q.lower))
    (hu : range (fun i => range (σ ∘ P.upper i)) = range (range ∘ Q.upper))
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {K : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
    (h : IntertwinesPaths σ J K) (hreg : P.IsMinusRegular p J) : Q.IsMinusRegular p K := by
  have hdd := d_eq_of_range_eq σ hl
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  dsimp only at *
  subst hdd
  have hσ : Injective (⇑σ) := σ.injective
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ P.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ P.upper_disjoint hud' hu
  have heq := pullbackPath_eqOn σ h
  intro x y φ u hu' hne
  exact isRegularDisc_congr_path heq (Transport.isRegularDisc_image ha hb hreg
    ((FurtherTheory.moduliSpace_congr heq _ _ _ _ φ).symm ▸ hu') hne)

/-- **The carried system.**  A coherent system of the second diagram gives one of the first, for
any data of the two, with the same signed counts of discs. -/
theorem exists_carriedSystem (A : AnalyticData P) (B : AnalyticData Q)
    (σ : P.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface)
    (hl : range (fun i => range (σ ∘ P.lower i)) = range (range ∘ Q.lower))
    (hu : range (fun i => range (σ ∘ P.upper i)) = range (range ∘ Q.upper))
    (o : CoherentOrientation {J | B.IsPath J} (torus (range ∘ Q.lower))
      (torus (range ∘ Q.upper))) :
    ∃ o' : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.lower))
        (torus (range ∘ P.upper)),
      ∀ J K, A.IsPath J → B.IsPath K → IntertwinesPaths σ J K →
        ∀ (x y : P.Generator) (x' y' : Q.Generator), Carries σ x.1 x'.1 → Carries σ y.1 y'.1 →
          ∀ z n, AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ P.lower)
              (range ∘ P.upper) z J x.1 y.1 (fun φ O => o'.diskSign (x := x) (y := y) J φ O) n =
            AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ Q.lower)
              (range ∘ Q.upper) (σ z) K x'.1 y'.1
              (fun φ O => o.diskSign (x := x') (y := y') K φ O) n := by
  classical
  have hdd := d_eq_of_range_eq σ hl
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
  dsimp only at *
  subst hdd
  have hσ : Injective (⇑σ) := σ.injective
  by_contra hG
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ P.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ P.upper_disjoint hud' hu
  let D' : PointedDiagram := ⟨g', k', P.d, hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud',
    htr', hwi', hwn', hlc', huc'⟩
  obtain ⟨õ, hõ⟩ := exists_tamedExtension (D := D') (A := B) o
  set Φ := realDiffeomorph (Transport.symMap (d := P.d) σ)
  obtain ⟨g, ⟨J₁, ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩, -, -, hpath⟩ :=
    Transport.exists_image_data ha hb A
  have hα := FarFloer.Sutured.image_torus_symMap (σ := σ) ha
  have hβ := FarFloer.Sutured.image_torus_symMap (σ := σ) hb
  have hP' : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J}
      {L | IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) L} := fun L hL =>
    isTamedPath_of_isNearlySymmetricPathFor hdiag hg D'.isCurveFamily_lower
      D'.isCurveFamily_upper D'.contMDiff_lower D'.contMDiff_upper hVT (hpath L hL)
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun L hL =>
    (tendsto_pullbackPath Φ.symm hL.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ L ∈ {J | A.IsPath J}, Intertwines Φ L (pullbackPath Φ.symm L) :=
    fun L _ => (intertwines_pullbackPath Φ.symm L).symm
  refine hG ⟨FarFloer.Sutured.pullbackOrientation hα hβ hP' hPc hPi õ,
    fun J K hJ hK hJK x y x' y' hx hy z n => ?_⟩
  have hcar : ∀ (w : P.Generator) (w' : ↥(torus (range ∘ lo) ∩ torus (range ∘ up))),
      Carries σ w.1 w'.1 → Transport.generatorMap ha hb w = w' := fun w w' h =>
    Subtype.ext (Carries.unique (by
      obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective w.1
      exact ⟨q, Equiv.refl _, hq, (Transport.symMap_mk σ q).symm.trans (congrArg _ hq)⟩) h)
  obtain rfl := hcar x x' hx
  obtain rfl := hcar y y' hy
  have heq : EqOn (pullbackPath Φ.symm J) K (Icc 0 1) := pullbackPath_eqOn σ hJK
  refine if_congr Iff.rfl rfl ?_
  refine Eq.trans ?_ (finsum_comp_equiv (Transport.classMap ha hb x.1 y.1))
  refine finsum_congr fun φ => if_congr (and_congr
    (forall_congr' fun μ => iff_congr (Transport.isMaslovIndex_classMap_iff ha hb φ μ).symm Iff.rfl)
    (forall_congr' fun k => iff_congr
      (Transport.isClassMultiplicity_classMap_iff ha hb z φ k).symm Iff.rfl)) ?_ rfl
  refine (FarFloer.Signs.Degeneration.finsum_diskSign_pullbackOrientation hα hβ hP' hPc hPi õ hJ
    (x := x) (y := y) (x' := Transport.generatorMap ha hb x)
    (y' := Transport.generatorMap ha hb y) rfl rfl φ
    (φ' := Transport.classMap ha hb x.1 y.1 φ) rfl).symm.trans ?_
  refine finsum_mem_congr (FurtherTheory.unparametrizedModuli_congr heq _ _ _ _ _) fun O _ => ?_
  have hKt : IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) K :=
    FarFloer.Signs.isTamedPath_of_isPath (D := D') (A := B) hK
  exact (FarFloer.Signs.diskSign_congr_path õ heq.symm hKt (hP' hJ) O).trans
    (FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) (o' := õ) hK hKt
      (fun r b hr hb => hõ _ K r b hK hr hb) O)

/-- **Signed counts of classes are weighted counts of discs** of one multiplicity. -/
theorem count_eq_weightCount {P : PointedDiagram} {A : AnalyticData P}
    (o : CoherentOrientation {J | A.IsPath J} (torus (range ∘ P.lower)) (torus (range ∘ P.upper)))
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    (hJ : A.IsPath J) (m : Fin P.k) (x y : P.Generator) (n : ℤ)
    (hfin : Finite (DiscLevels.LevelDisc P.lower P.upper (P.w m) J x y n)) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ P.lower)
        (range ∘ P.upper) (P.w m) J x.1 y.1 (fun φ O => o.diskSign (x := x) (y := y) J φ O) n =
      DiscLevels.weightCount (fun _ _ t : _ => t.1.1)
        (fun a b (t : Disc P.lower P.upper J a b) => o.diskSign (x := a) (y := b) J t.1.1 t.2.1)
        (P.w m) x y n := by
  classical
  obtain ⟨õ, hõ⟩ := exists_tamedExtension o
  have hJt : IsTamedPath (torus (range ∘ P.lower)) (torus (range ∘ P.upper)) J :=
    FarFloer.Signs.isTamedPath_of_isPath (A := A) hJ
  have hsign : ∀ (a b : P.Generator) (φ : Cls P.lower P.upper a b) O,
      õ.diskSign (x := a) (y := b) J φ O = o.diskSign (x := a) (y := b) J φ O := fun a b φ O =>
    FarFloer.Signs.diskSign_eq_of_sign_eq (o := o) (o' := õ) hJ hJt
      (fun r b hr hb => hõ _ J r b hJ hr hb) O
  have hiff : ∀ φ : Cls P.lower P.upper x y,
      AnalyticDiagram.integralHomology.IsCounted SymmetricProductSpace.mk (range ∘ P.lower)
        (range ∘ P.upper) (P.w m) φ n ↔
      IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w m) φ n := fun φ =>
    ⟨fun h => ⟨(h.1 1).2 rfl, (h.2 n).2 rfl⟩, fun h =>
      ⟨fun μ => ⟨fun h' => (DiagramClasses.existsUnique_hasClassMaslovIndex P.isCurveFamily_lower
          P.isCurveFamily_upper P.crosses φ).unique h' h.1, fun e => e ▸ h.1⟩,
        fun k => ⟨fun h' => (existsUnique_mult φ (P.w_notMem m)).unique h' h.2, fun e => e ▸ h.2⟩⟩⟩
  rcases lt_or_ge n 0 with hn | hn
  · refine (if_pos hn).trans (DiscLevels.weightCount_of_neg (fun a b t k hk => ?_) x y hn).symm
    obtain ⟨⟨φ, hφ⟩, O, u, hu, rfl⟩ := t
    exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu (P.w_notMem m) hk
  have h := tamedCount_eq_signedCount õ m (S := univ) ⟨x, trivial⟩ ⟨y, trivial⟩ n hfin
  refine (if_neg hn.not_gt).trans (Eq.trans ?_ (h.symm.trans ?_))
  · refine finsum_congr fun φ => ?_
    by_cases hφ : IsMaslovIndex (range ∘ P.lower) (range ∘ P.upper) φ 1 ∧
        IsClassMultiplicity (range ∘ P.lower) (range ∘ P.upper) (P.w m) φ n
    · exact (if_pos ((hiff φ).2 hφ)).trans ((finsum_mem_congr rfl fun O _ =>
        (hsign x y φ O).symm).trans (if_pos hφ).symm)
    · exact (if_neg fun h' => hφ ((hiff φ).1 h')).trans (if_neg hφ).symm
  · exact finsum_congr fun t => hsign x y _ _

end FurtherProofs.ContactClass

end
