import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.PlusDeformation
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.PushedSigns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.PushedTamed
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.HFInvariance.Proofs.TamedContinuation

/-!
# Biholomorphic placed diagrams are matched

A biholomorphism of surfaces over the manifold that carries circles, basepoint and generators of
one placed diagram to those of another carries data, regular paths, classes with their domains and
the maps dual to these, and pulls systems of orientations back.  So differences of systems are
kept and regular paths of any data give isomorphic homology over the integers (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, p.40 and Theorem 6.1).

## Main results

* `FurtherProofs.DInvariant.HeegaardFloer.exists_tamedCount_eq_of_biholomorph`: the systems and
  the counts.
* `FurtherProofs.DInvariant.HeegaardFloer.exists_tamedCount_eq_of_biholomorph'`: the other
  direction.
* `FurtherProofs.DInvariant.HeegaardFloer.biholomorph_symm_hypotheses`: the inverse
  biholomorphism.
* `FurtherProofs.DInvariant.HeegaardFloer.signedMatched_of_biholomorph`: the matching. -/

open scoped Manifold ContDiff Polynomial ENNReal

open Set Function FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation

open HeegaardFloer.ModuliTransport

open FloerAnalysis.FlavourLevels (IsPlusRegular PlusPath exists_isPlusRegular
  holdsForGenericPath_isPlusRegular)

noncomputable section

namespace FurtherProofs.DInvariant.HeegaardFloer

open _root_.HeegaardFloer

open FurtherProofs.DInvariant

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {f : Flavour}

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **Systems and counts of biholomorphic placed diagrams**: the systems of the image are pulled
back with their differences, and some regular paths have the same signed counts. -/
theorem exists_tamedCount_eq_of_biholomorph {P Q : PlacedSet Y}
    (σ : P.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.diagram.Surface)
    (hl : range (fun i => range (σ ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower))
    (hu : range (fun i => range (σ ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper))
    (hw : σ '' range P.diagram.w = range Q.diagram.w) (hk : P.diagram.k = 1)
    (himg : FlavourLevels.IsImageSet σ P.gens Q.gens)
    (hemb : Topology.IsEmbedding P.map) (hmap : Q.map ∘ σ = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hPa : FlavourLevels.HasDomainAntichain P.diagram P.gens)
    (hQa : FlavourLevels.HasDomainAntichain Q.diagram Q.gens) :
    ∃ ν : TamedOrientations Q.diagram → TamedOrientations P.diagram,
      (∀ õ õ' δ, HasTamedDifference Q õ õ' δ → HasTamedDifference P (ν õ) (ν õ') δ) ∧
      ∃ (A₀ : AnalyticData P.diagram) (J₀ : PlusPath P.diagram) (A₁ : AnalyticData Q.diagram)
        (K : PlusPath Q.diagram) (E : P.gens ≃ Q.gens),
        IsPlusRegular A₀ J₀ ∧ IsPlusRegular A₁ K ∧
          ∀ õ (m : Fin Q.diagram.k) (m' : Fin P.diagram.k) a b n,
            tamedCount õ m K Q.gens (E a) (E b) n = tamedCount (ν õ) m' J₀ P.gens a b n := by
  classical
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨D, HL, HU, ι, G⟩ := P
  obtain ⟨D', HL', HU', ι', G'⟩ := Q
  dsimp only at *
  subst hlow hup
  have hkk : D'.k = D.k := FlavourLevels.k_eq_of_image_range_eq σ.injective hw
  have hk' : D'.k = 1 := hkk.trans hk
  have hgd := D.d_add_one
  have hgd' := D'.d_add_one
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hσ : Injective (⇑σ) := σ.injective
  have hdd : d' = D.d := by
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
      (f := fun i => range (σ ∘ D.lower i)) (fun i i' hii' =>
        Transport.injective_range_of_disjoint D.lower_disjoint (hσ.image_injective (by
          simpa only [range_comp] using hii')))
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hdd
  dsimp only at *
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ D.upper_disjoint hud' hu
  let D' : PointedDiagram := ⟨g', k', D.d, hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud',
    htr', hwi', hwn', hlc', huc'⟩
  have : Subsingleton (Fin D.k) := by rw [hk]; infer_instance
  have : Subsingleton (Fin k') := by rw [show k' = 1 from hk']; infer_instance
  have hoff : ∀ p, σ p ∈ offCurves (range ∘ lo) (range ∘ up) ↔
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := fun p => by
    have hU : ∀ {c : Fin D.d → Set D.Surface} {c' : Fin D.d → Set S'} {τ : Equiv.Perm (Fin D.d)},
        (∀ k, c' k = σ '' c (τ k)) → curveUnion c' = σ '' curveUnion c := fun {c c' τ} h => by
      simp only [curveUnion, image_iUnion, h]
      exact τ.surjective.iUnion_comp fun k => σ '' c k
    simp only [offCurves, mem_compl_iff, hU ha, hU hb, ← image_union, hσ.mem_set_image]
  have hwσ : ∀ (m : Fin D.k) (m' : Fin D'.k), w' m' = σ (D.w m) := fun m m' => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hw.ge (mem_range_self m')
    rw [Subsingleton.elim m i]
    exact hi.symm
  -- data, systems and classes
  obtain ⟨A₀⟩ := Diag.nonempty_analyticData D
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := Transport.exists_image_data ha hb A₀
  let A₁ : AnalyticData D' :=
    { marked := σ '' A₀.marked
      nearDiagonal := Transport.symMap σ '' A₀.nearDiagonal
      metric := g
      isData := hdata.elim fun _ h => h.1
      meetsEveryRegion := hmeet
      disjoint_closure := hdis
      w_mem := fun m' => by
        show w' m' ∈ σ '' A₀.marked
        exact (hwσ ⟨0, hk ▸ one_pos⟩ m').symm ▸ mem_image_of_mem σ (A₀.w_mem _) }
  set Φ := realDiffeomorph (Transport.symMap (d := D.d) σ)
  have hα := FarFloer.Sutured.image_torus_symMap (σ := σ) ha
  have hβ := FarFloer.Sutured.image_torus_symMap (σ := σ) hb
  have hP' : MapsTo (pullbackPath Φ.symm) {J | A₀.IsPath J}
      {L | IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) L} :=
    fun L hL => FarFloer.Signs.isTamedPath_of_isPath (A := A₁) (hpath L hL)
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A₀.IsPath J} := fun L hL =>
    (tendsto_pullbackPath Φ.symm hL.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ L ∈ {J | A₀.IsPath J}, Intertwines Φ L (pullbackPath Φ.symm L) :=
    fun L _ => (intertwines_pullbackPath Φ.symm L).symm
  let pulled : TamedOrientations D' → CoherentOrientation {J | A₀.IsPath J}
      (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) :=
    fun õ => FarFloer.Sutured.pullbackOrientation hα hβ hP' hPc hPi õ
  choose ν hν using fun õ => exists_tamedExtension (A := A₀) (pulled õ)
  have hgen : ∀ x : D.Generator, x ∈ G ↔ Transport.generatorMap ha hb x ∈ G' := fun x => by
    obtain ⟨q, hq⟩ := SymmetricProductSpace.mk_surjective x.1
    refine himg rfl x _ q hq.symm ?_
    show Transport.symMap σ x.1 = _
    rw [← hq, Transport.symMap_mk]
    rfl
  have hemb' : Topology.IsEmbedding ι' := by
    have e : ι' = ι ∘ σ.symm := funext fun p => by
      show ι' p = ι (σ.symm p)
      rw [← hmap]
      simp
    exact e ▸ hemb.comp σ.toHomeomorph.symm.isEmbedding
  refine ⟨ν, fun õ õ' δ hd x hx φ T θ hc hm hθ => ?_, A₀, ?_⟩
  · -- differences
    have hmult := fun (p : D.Surface) (n : ℤ) =>
      Transport.isClassMultiplicity_classMap_iff ha hb p φ n
    have key := hd (Transport.generatorMap ha hb x) ((hgen x).1 hx)
      (Transport.classMap ha hb x.1 x.1 φ) T θ
      (hc.imp (fun h m' => by
          show IsClassMultiplicity _ _ (w' m') _ 0
          rw [hwσ ⟨0, hk ▸ one_pos⟩ m']
          exact (hmult _ 0).2 (h _))
        fun h => by
          show g' = 1
          have : k' = D.k := hkk
          change D.genus = 1 at h
          omega)
      (fun p hp => by
        obtain ⟨q, rfl⟩ := σ.surjective p
        refine (hmult q _).2 ?_
        show IsClassMultiplicity _ _ q φ (T (ι' (σ q)))
        rw [show ι' (σ q) = ι q from congrFun hmap q]
        exact hm q ((hoff q).1 hp))
      (hθ.congr_range (fun i => hemb.comp (D.lower_isSmoothEmbedding i).isEmbedding)
        (fun i => hemb'.comp (hls' i).isEmbedding)
        (fun i => hemb.comp (D.upper_isSmoothEmbedding i).isEmbedding)
        (fun i => hemb'.comp (hus' i).isEmbedding) (τ := π) (σ := ρ)
        (fun i => by
          show range (ι' ∘ lo i) = range (ι ∘ D.lower (π i))
          rw [range_comp, show range (lo i) = σ '' range (D.lower (π i)) from ha i, ← image_comp,
            hmap, ← range_comp])
        fun i => by
          show range (ι' ∘ up i) = range (ι ∘ D.upper (ρ i))
          rw [range_comp, show range (up i) = σ '' range (D.upper (ρ i)) from hb i, ← image_comp,
            hmap, ← range_comp])
    refine hasSignRatio_of_complexPath fun r b hr hb' => ?_
    have hJ : A₀.IsPath (complexPath _ _) :=
      A₀.toNearlySymmetricData.isPath_complexStructurePath
    rw [hν õ' φ _ r b hJ hr hb', hν õ φ _ r b hJ hr hb']
    exact key _ _ (hP' hJ) (FarFloer.Sutured.isOver_pushRep hα hβ rfl rfl hr) b
      ((FarFloer.Sutured.operator_pushRep (hPi _ hJ) r).symm ▸ hb')
  · -- counts
    obtain ⟨J₀, hJ₀, hr₀⟩ : ∃ J₀, A₀.IsPath J₀ ∧ D.IsMinusRegular 3 J₀ := exists_isPlusRegular A₀
    set K := pullbackPath Φ.symm J₀
    have hK : A₁.IsPath K := hpath J₀ hJ₀
    have hKr : D'.IsMinusRegular 3 K := fun a b ψ u hu hnc =>
      Transport.isRegularDisc_image ha hb hr₀ hu hnc
    obtain ⟨l, v, hv⟩ := A₀.exists_range_eq_marked
    obtain ⟨l', v', hv'⟩ := A₁.exists_range_eq_marked
    refine ⟨J₀, A₁, K, (Transport.generatorMap ha hb).subtypeEquiv hgen, ⟨hJ₀, hr₀⟩, ⟨hK, hKr⟩,
      fun õ m m' a b n => ?_⟩
    rw [tamedCount_eq_signedCount (D := D') õ m _ _ n (A₁.finite_levelDisc hp hp' hK hKr hk' m hv'
        hQa ((hgen a.1).1 a.2) ((hgen b.1).1 b.2) n),
      tamedCount_eq_signedCount (ν õ) m' a b n (A₀.finite_levelDisc hp hp' hJ₀ hr₀ hk m' hv
        hPa a.2 b.2 n)]
    unfold CoherentOrientation.signedCount
    refine (finsum_comp_equiv (Transport.classMap ha hb a.1.1 b.1.1)).symm.trans
      (finsum_congr fun φ => ?_)
    beta_reduce
    have hiff : IsMaslovIndex (range ∘ lo) (range ∘ up)
          (Transport.classMap ha hb a.1.1 b.1.1 φ) 1 ∧
          IsClassMultiplicity (range ∘ lo) (range ∘ up) (w' m)
            (Transport.classMap ha hb a.1.1 b.1.1 φ) n ↔
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
          IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m') φ n := by
      rw [hwσ m' m]
      exact and_congr (Transport.isMaslovIndex_classMap_iff ha hb φ 1)
        (Transport.isClassMultiplicity_classMap_iff ha hb _ φ n)
    split_ifs with h h' h'
    · refine (FarFloer.Signs.Degeneration.finsum_diskSign_pullbackOrientation hα hβ hP' hPc hPi
        õ hJ₀ (x := a.1) (y := b.1) (x' := Transport.generatorMap ha hb a.1)
        (y' := Transport.generatorMap ha hb b.1) rfl rfl φ
        (φ' := Transport.classMap ha hb a.1.1 b.1.1 φ) rfl).trans ?_
      refine finsum_mem_congr rfl fun O _ => ?_
      exact (FarFloer.Signs.diskSign_eq_of_sign_eq (o := pulled õ) (o' := ν õ) hJ₀
        (FarFloer.Signs.isTamedPath_of_isPath hJ₀)
        (fun r b' hr'' hb'' => hν õ φ J₀ r b' hJ₀ hr'' hb'') O).symm
    · exact absurd (hiff.1 h) h'
    · exact absurd (hiff.2 h') h
    · rfl

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A biholomorphism over the space that carries circles, basepoint and generators carries them
back. -/
theorem biholomorph_symm_hypotheses {P Q : PlacedSet Y}
    (σ : P.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.diagram.Surface)
    (hl : range (fun i => range (σ ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower))
    (hu : range (fun i => range (σ ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper))
    (hw : σ '' range P.diagram.w = range Q.diagram.w) (hk : P.diagram.k = 1)
    (himg : FlavourLevels.IsImageSet σ P.gens Q.gens)
    (hemb : Topology.IsEmbedding P.map) (hmap : Q.map ∘ σ = P.map) :
    range (fun i => range (σ.symm ∘ Q.diagram.lower i)) = range (range ∘ P.diagram.lower) ∧
      range (fun i => range (σ.symm ∘ Q.diagram.upper i)) = range (range ∘ P.diagram.upper) ∧
      σ.symm '' range Q.diagram.w = range P.diagram.w ∧ Q.diagram.k = 1 ∧
      FlavourLevels.IsImageSet σ.symm Q.gens P.gens ∧ Topology.IsEmbedding Q.map ∧
      P.map ∘ σ.symm = Q.map := by
  have hback : ∀ {n m : ℕ} {c : Fin n → Circle → P.diagram.Surface}
      {c' : Fin m → Circle → Q.diagram.Surface},
      range (fun i => range (σ ∘ c i)) = range (range ∘ c') →
        range (fun i => range (σ.symm ∘ c' i)) = range (range ∘ c) := fun {n m c c'} h => by
    calc range (fun i => range (σ.symm ∘ c' i))
        = image σ.symm '' range (range ∘ c') := by
          rw [← range_comp]
          exact congrArg range (funext fun i => range_comp σ.symm (c' i))
      _ = range (range ∘ c) := by
          rw [← h, ← range_comp]
          refine congrArg range (funext fun i => ?_)
          simp [Function.comp_def, ← range_comp]
  have hm : P.map ∘ σ.symm = Q.map := funext fun p => by
    rw [← hmap]
    simp
  refine ⟨hback hl, hback hu, ?_, (FlavourLevels.k_eq_of_image_range_eq σ.injective hw).trans hk,
    fun h x y q hx hy => ?_, hm ▸ hemb.comp σ.toHomeomorph.symm.isEmbedding, hm⟩
  · rw [← hw, image_image]
    simp
  · refine (himg h.symm y x (fun i => σ.symm (q (Fin.cast h i))) hy ?_).symm
    rw [hx]
    exact congrArg SymmetricProductSpace.mk (funext fun i => by simp)

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Systems and counts of biholomorphic placed diagrams, in the direction of the biholomorphism. -/
theorem exists_tamedCount_eq_of_biholomorph' {P Q : PlacedSet Y}
    (σ : P.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.diagram.Surface)
    (hl : range (fun i => range (σ ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower))
    (hu : range (fun i => range (σ ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper))
    (hw : σ '' range P.diagram.w = range Q.diagram.w) (hk : P.diagram.k = 1)
    (himg : FlavourLevels.IsImageSet σ P.gens Q.gens)
    (hemb : Topology.IsEmbedding P.map) (hmap : Q.map ∘ σ = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hPa : FlavourLevels.HasDomainAntichain P.diagram P.gens)
    (hQa : FlavourLevels.HasDomainAntichain Q.diagram Q.gens) :
    ∃ ν : TamedOrientations P.diagram → TamedOrientations Q.diagram,
      (∀ õ õ' δ, HasTamedDifference P õ õ' δ → HasTamedDifference Q (ν õ) (ν õ') δ) ∧
      ∃ (A₀ : AnalyticData Q.diagram) (J₀ : PlusPath Q.diagram) (A₁ : AnalyticData P.diagram)
        (K : PlusPath P.diagram) (E : Q.gens ≃ P.gens),
        IsPlusRegular A₀ J₀ ∧ IsPlusRegular A₁ K ∧
          ∀ õ (m : Fin P.diagram.k) (m' : Fin Q.diagram.k) a b n,
            tamedCount õ m K P.gens (E a) (E b) n = tamedCount (ν õ) m' J₀ Q.gens a b n := by
  obtain ⟨hl', hu', hw', hk', himg', hemb', hmap'⟩ :=
    biholomorph_symm_hypotheses σ hl hu hw hk himg hemb hmap
  exact exists_tamedCount_eq_of_biholomorph σ.symm hl' hu' hw' hk' himg' hemb' hmap' hlow.symm
    hup.symm hQa hPa

omit [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- **Biholomorphic placed diagrams are matched**: the systems of the image are pulled back. -/
theorem signedMatched_of_biholomorph {P Q : PlacedSet Y}
    (σ : P.diagram.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.diagram.Surface)
    (hl : range (fun i => range (σ ∘ P.diagram.lower i)) = range (range ∘ Q.diagram.lower))
    (hu : range (fun i => range (σ ∘ P.diagram.upper i)) = range (range ∘ Q.diagram.upper))
    (hw : σ '' range P.diagram.w = range Q.diagram.w) (hk : P.diagram.k = 1)
    (himg : FlavourLevels.IsImageSet σ P.gens Q.gens)
    (hemb : Topology.IsEmbedding P.map) (hmap : Q.map ∘ σ = P.map)
    (hlow : Q.lowerBody = P.lowerBody) (hup : Q.upperBody = P.upperBody)
    (hP : FlavourLevels.IsClassClosed P.diagram P.gens) (hPf : AdmitsFlavour P.diagram P.gens f)
    (hQ : FlavourLevels.IsClassClosed Q.diagram Q.gens) (hQf : AdmitsFlavour Q.diagram Q.gens f) :
    SignedMatched f Q P := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  have hk' : Q.diagram.k = 1 := (FlavourLevels.k_eq_of_image_range_eq σ.injective hw).trans hk
  obtain ⟨ν, hdiff, A₀, J₀, A₁, K, E, hJ₀, hK, hcount⟩ := exists_tamedCount_eq_of_biholomorph σ
    hl hu hw hk himg hemb hmap hlow hup hPf.hasDomainAntichain hQf.hasDomainAntichain
  refine ⟨ν, fun _ _ => hdiff, fun A A' => ⟨IsPlusRegular A, IsPlusRegular A',
    holdsForGenericPath_isPlusRegular A, holdsForGenericPath_isPlusRegular A',
    fun J J' hJ hJ' m m' õ => ?_⟩⟩
  obtain ⟨e₁⟩ := nonempty_tamedHomology_equiv A hp hp' hk' m hJ.1 hJ.2 hK.2 A₁ hK.1 õ hQ hQf
  obtain ⟨e₂⟩ :=
    nonempty_tamedHomology_equiv A₀ hp hp' hk m' hJ₀.1 hJ₀.2 hJ'.2 A' hJ'.1 (ν õ) hP hPf
  obtain ⟨e₃⟩ := FlavourLevels.nonempty_linearEquiv_of_units (L := f.levels)
    (c := tamedCount (ν õ) m' J₀ P.gens) (c' := tamedCount õ m K Q.gens) E (fun _ => 1)
    fun a b n => by rw [Units.val_one, one_mul, mul_one, hcount õ m m' a b n]
  exact ⟨(e₁.trans e₃.symm).trans e₂⟩

end FurtherProofs.DInvariant.HeegaardFloer

end
