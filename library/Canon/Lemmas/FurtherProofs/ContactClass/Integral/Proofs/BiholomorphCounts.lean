/-
Lemmas only: signed counts at given paths of biholomorphic diagrams.
-/
import Canon.FloerAnalysis.Naturality.DiagramImage
import Canon.Lemmas.FloerApplications.Signs.PathCongr
import Canon.Lemmas.FloerApplications.Sutured.BiholomorphismHomology
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.StabilisationMatched
import Canon.Lemmas.HeegaardFloer.AdmissibleCongr
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.MatchedSystems

/-!
# Signed counts of biholomorphic diagrams

A biholomorphism of surfaces that carries circles and basepoint of one diagram to those of another
pulls systems of orientations back.  Where it intertwines two paths of almost complex structures at
the times between `0` and `1`, it carries the orbits of one to those of the other, and a system of
the image and its pullback give them the same signs.  So the signed counts at the two paths agree,
and the two systems are matched.

## Main results

* `FurtherProofs.ContactClass.exists_isMatchedWith_of_intertwines`: the system and the counts.
-/

open scoped Manifold ContDiff
open Set Function FloerAnalysis FloerAnalysis.Degeneration FloerAnalysis.Orientation
open HeegaardFloer HeegaardFloer.ModuliTransport
open FloerAnalysis.FlavourLevels (PlusPath levelOrbits)

noncomputable section

namespace FurtherProofs.ContactClass

variable {D Q : PointedDiagram}

/-- **Given paths of biholomorphic diagrams**: where a biholomorphism intertwines two paths, each
system of the image is matched with one of the first diagram that has its signed counts. -/
theorem exists_isMatchedWith_of_intertwines {h : D.Surface ≃ₜ Q.Surface}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    (hl : range (fun i => range (h ∘ D.lower i)) = range (range ∘ Q.lower))
    (hu : range (fun i => range (h ∘ D.upper i)) = range (range ∘ Q.upper))
    (hw : h '' range D.w = range Q.w) (hk : D.k = 1)
    {A₀ : AnalyticData D} {J₀ : PlusPath D} (hJ₀ : A₀.IsPath J₀)
    {A₁ : AnalyticData Q} {J₁ : PlusPath Q} (hJ₁ : A₁.IsPath J₁)
    (hJ : IntertwinesPaths h J₀ J₁) (õ : TamedOrientations Q) :
    ∃ o : TamedOrientations D, IsMatchedWith h o õ ∧
      ∀ (m : Fin Q.k) (m' : Fin D.k) {S : Set D.Generator} {S' : Set Q.Generator} (a b : S)
        (a' b' : S'), Carries h a.1.1 a'.1.1 → Carries h b.1.1 b'.1.1 → ∀ n,
          tamedCount õ m J₁ S' a' b' n = tamedCount o m' J₀ S a b n := by
  classical
  obtain ⟨σ, rfl⟩ : ∃ σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ Q.Surface, σ.toHomeomorph = h :=
    ⟨⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
      (Transport.contMDiff_omega hh').of_le le_top⟩, rfl⟩
  have hkk : Q.k = D.k := FlavourLevels.k_eq_of_image_range_eq σ.injective hw
  have hk' : Q.k = 1 := hkk.trans hk
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := Q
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
  have hwσ : ∀ (m : Fin D.k) (m' : Fin D'.k), w' m' = σ (D.w m) := fun m m' => by
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := hw.ge (mem_range_self m')
    rw [Subsingleton.elim m i]
    exact hi.symm
  -- data and the system pulled back
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := Transport.exists_image_data ha hb A₀
  let A₂ : AnalyticData D' :=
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
    fun L hL => FarFloer.Signs.isTamedPath_of_isPath (A := A₂) (hpath L hL)
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A₀.IsPath J} := fun L hL =>
    (tendsto_pullbackPath Φ.symm hL.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ L ∈ {J | A₀.IsPath J}, Intertwines Φ L (pullbackPath Φ.symm L) :=
    fun L _ => (intertwines_pullbackPath Φ.symm L).symm
  let pulled : CoherentOrientation {J | A₀.IsPath J} (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) := FarFloer.Sutured.pullbackOrientation hα hβ hP' hPc hPi õ
  obtain ⟨o, ho⟩ := exists_tamedExtension (A := A₀) pulled
  refine ⟨o, ?_, fun m m' {S S'} a b a' b' hax hbx n => ?_⟩
  · -- the matching at the complex structures
    have hJ : A₀.IsPath (complexStructurePath _) :=
      A₀.toNearlySymmetricData.isPath_complexStructurePath
    have himage := isImageSystem_pullbackOrientation (J := complexStructurePath _) hα hβ hP' hPc
      hPi õ
    rw [pullbackPath_realDiffeomorph_symm] at himage
    refine isMatchedWith_of_isImageSystem hα hβ fun x y x' y' hx hy φ φ' r b hr hr' hb => ?_
    rw [ho φ _ r b hJ hr hb]
    exact himage x y x' y' hx hy φ φ' r b hr hr' hb
  · -- counts
    have hΦ : ∀ x, Carries σ.toHomeomorph x (Φ x) := fun x => by
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective x
      exact ⟨q, Equiv.refl _, rfl, (Transport.symMap_mk (σ := σ) q).symm⟩
    -- the path on the image is the image of the path
    have hKJ : EqOn (pullbackPath Φ.symm J₀) J₁ (Icc 0 1) := fun r hr => by
      obtain ⟨F, hF, hFJ⟩ := hJ
      obtain rfl : F = Φ := funext fun x => (hF x).unique (hΦ x)
      funext x
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨y, rfl⟩ := Φ.surjective x
      obtain ⟨w, rfl⟩ := (Φ.mfderivToContinuousLinearEquiv (by simp) y).surjective v
      exact (hPi J₀ hJ₀ r y w).symm.trans (hFJ r hr y w)
    obtain ⟨a', ha'⟩ := a'
    obtain ⟨b', hb'⟩ := b'
    obtain rfl : a' = Transport.generatorMap ha hb a.1 := Subtype.ext (hax.unique (hΦ _))
    obtain rfl : b' = Transport.generatorMap ha hb b.1 := Subtype.ext (hbx.unique (hΦ _))
    have horb : ∀ φ : Cls D.lower D.upper a.1 b.1,
        unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J₁ (torus (range ∘ lo)) (torus (range ∘ up))
            (Transport.generatorMap ha hb a.1).1 (Transport.generatorMap ha hb b.1).1
            (Transport.classMap ha hb a.1.1 b.1.1 φ) =
          (fun O => compEquiv Φ '' O) '' Orbits D.lower D.upper J₀ φ := fun φ =>
      (FurtherTheory.unparametrizedModuli_congr hKJ _ _ _ _ _).symm.trans
        (FarFloer.Sutured.unparametrizedModuli_classImage hα hβ (hPi J₀ hJ₀) φ)
    have hinj : Injective fun O : Set C(Metric.closedBall (0 : ℂ) 1,
        SymmetricProductSpace D.Surface D.d) => compEquiv Φ '' O :=
      Set.image_injective.2 (compEquiv Φ).injective
    have hlev : (fun O => compEquiv Φ '' O) '' levelOrbits D m' J₀ a.1 b.1 n =
        levelOrbits D' m J₁ (Transport.generatorMap ha hb a.1)
          (Transport.generatorMap ha hb b.1) n := by
      have hiff : ∀ φ : Cls D.lower D.upper a.1 b.1,
          IsMaslovIndex (range ∘ lo) (range ∘ up) (Transport.classMap ha hb a.1.1 b.1.1 φ) 1 ∧
            IsClassMultiplicity (range ∘ lo) (range ∘ up) (w' m)
              (Transport.classMap ha hb a.1.1 b.1.1 φ) n ↔
          IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 ∧
            IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m') φ n := fun φ => by
        rw [hwσ m' m]
        exact and_congr (Transport.isMaslovIndex_classMap_iff ha hb φ 1)
          (Transport.isClassMultiplicity_classMap_iff ha hb _ φ n)
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨O, ⟨φ, h1, h2, hO⟩, rfl⟩
        obtain ⟨h1', h2'⟩ := (hiff φ).2 ⟨h1, h2⟩
        exact ⟨_, h1', h2', (horb φ).ge (mem_image_of_mem _ hO)⟩
      · rintro O' ⟨ψ, h1, h2, hO'⟩
        obtain ⟨φ, rfl⟩ := (Transport.classMap ha hb a.1.1 b.1.1).surjective ψ
        obtain ⟨h1', h2'⟩ := (hiff φ).1 ⟨h1, h2⟩
        obtain ⟨O, hO, rfl⟩ := (horb φ).le hO'
        exact ⟨O, ⟨φ, h1', h2', hO⟩, rfl⟩
    refine FloerTheory.HFInvariance.tamedCount_eq_of_levelOrbits (D := D) (D' := D') o õ m' m
      J₀ J₁ ((Equiv.Set.image _ _ hinj).trans (Equiv.setCongr hlev)) fun O φ ψ _ hO hO' => ?_
    obtain rfl : ψ = Transport.classMap ha hb a.1.1 b.1.1 φ :=
      eq_of_mem_unparametrizedModuli hO' ((horb φ).ge (mem_image_of_mem _ hO))
    refine (FarFloer.Signs.diskSign_congr_path õ hKJ (hP' hJ₀)
      (FarFloer.Signs.isTamedPath_of_isPath hJ₁) _).trans (Eq.trans ?_
      (FarFloer.Signs.diskSign_eq_of_sign_eq (o := pulled) (o' := o) hJ₀
        (FarFloer.Signs.isTamedPath_of_isPath hJ₀)
        (fun r c hr hc => ho φ J₀ r c hJ₀ hr hc) O.1).symm)
    simp only [pulled, CoherentOrientation.diskSign,
      FarFloer.Sutured.hasDiskSign_pullback_iff hα hβ hP' hPc hPi õ hJ₀]
    rfl

end FurtherProofs.ContactClass

end
