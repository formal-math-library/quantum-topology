/-
Lemmas only: one line is carried by diffeomorphisms to diagrams with any basepoint.
-/
import Canon.Lemmas.FloerApplications.Signs.Proofs.CoordinateBiholomorph
import Canon.Lemmas.FloerTheory.TwistedInfinity.Proofs.DeformedLines

/-!
# One line along diffeomorphisms

A biholomorphism carries data, regular paths, classes and systems of orientations with their signed
counts.  An orientation preserving diffeomorphism that carries the circles of one diagram to those
of another is the end of a deformation of the complex structure.  So every system of orientations of
the second diagram has a partner of the first: when with the partner the homology of the signed
differential with twisted coefficients is `ℤ` on a torsion part, it is `ℤ` on the image of the part
for the same character, whatever the basepoint.  The partner of a coordinate system is a coordinate
system.

## Main definitions

* `FloerTheory.TwistedInfinity.HasCoordinateLinesAt`: one line for the coordinate systems.

## Main results

* `FloerTheory.TwistedInfinity.exists_hasSameCounts_of_biholomorph`: the counts along biholomorphisms.
* `FloerTheory.TwistedInfinity.exists_hasLineOn_of_biholomorph`: biholomorphisms.
* `FloerTheory.TwistedInfinity.exists_hasLineOn_of_diffeomorph`: diffeomorphisms.
* `FloerTheory.TwistedInfinity.exists_hasOneLine_partner`: generic paths.
* `FloerTheory.TwistedInfinity.exists_forall_hasOneLine`: generic paths, all systems.
* `FloerTheory.TwistedInfinity.exists_hasOneLine_of_isCoordinateSystem`: generic paths, coordinate
  systems.
-/

open Set Function HeegaardFloer HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily
open FloerAnalysis.FlavourLevels FloerAnalysis.Orientation FarFloer FloerTheory.TorsionNonvanishing
open FloerTheory.AbsoluteGrading (IsTorsionAt)
open FarFloer.Signs (IsCoordinateSystem)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FloerTheory.TwistedInfinity

variable {R : Type*} [CommRing R] {l : ℕ}

/-- Points are off the circles when their images are off the images. -/
theorem mem_offCurves_iff_of_injective {D D' : PointedDiagram} {e : D.Surface → D'.Surface}
    (he : Injective e) (hl : range (fun i => range (e ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (e ∘ D.upper i)) = range (range ∘ D'.upper)) (p : D.Surface) :
    e p ∈ offCurves (range ∘ D'.lower) (range ∘ D'.upper) ↔
      p ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) := by
  show e p ∉ Manifold3.circleSet D'.lower ∪ Manifold3.circleSet D'.upper ↔
    p ∉ Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper
  rw [Transport.circleSet_eq_image hl, Transport.circleSet_eq_image hu, ← image_union]
  exact not_congr he.mem_set_image

/-- **Systems and counts along a biholomorphism** that carries circles and basepoint: at some
regular paths every system of the second diagram has a partner of the first with the same signed
counts of the classes.  The partner of a coordinate system is one. -/
theorem exists_hasSameCounts_of_biholomorph {D D' : PointedDiagram}
    (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    (hw : range D'.w ⊆ σ '' range D.w) {G : Set D.Generator} {G' : Set D'.Generator}
    (himg : IsImageSet σ G G') :
    ∃ (c : ClassCorrespondence D D' σ) (A : AnalyticData D) (J : PlusPath D)
      (A' : AnalyticData D') (J' : PlusPath D'), (∀ x, x ∈ G ↔ c.gen x ∈ G') ∧
        IsPlusRegular A J ∧ IsPlusRegular A' J' ∧ ∀ os' : TamedSystem D', ∃ os : TamedSystem D,
          (IsCoordinateSystem os' → IsCoordinateSystem os) ∧ c.HasSameCounts G J J' os os' := by
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hσ : Injective (⇑σ) := σ.injective
  obtain ⟨g', k', d', hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud', htr', hwi',
    hwn', hlc', huc'⟩ := D'
  have hd : d' = D.d := by
    obtain ⟨τ, -⟩ := Transport.exists_equiv_of_range_eq
      (f := fun i => range (σ ∘ D.lower i)) (fun i i' hii' =>
        Transport.injective_range_of_disjoint D.lower_disjoint (hσ.image_injective (by
          simpa only [range_comp] using hii')))
      (Transport.injective_range_of_disjoint hld') hl
    exact Fin.equiv_iff_eq.1 ⟨τ⟩
  subst hd
  obtain ⟨π, ha⟩ := Transport.exists_perm_of_range_eq hσ D.lower_disjoint hld' hl
  obtain ⟨ρ, hb⟩ := Transport.exists_perm_of_range_eq hσ D.upper_disjoint hud' hu
  obtain ⟨A⟩ := Diag.nonempty_analyticData D
  obtain ⟨g, hdata, hmeet, hdis, hpath⟩ := Transport.exists_image_data ha hb A
  let D' : PointedDiagram := ⟨g', k', D.d, hd1', hd0', S', hS', lo, up, w', hls', hus', hld', hud',
    htr', hwi', hwn', hlc', huc'⟩
  let A' : AnalyticData D' :=
    { marked := σ '' A.marked
      nearDiagonal := Transport.symMap σ '' A.nearDiagonal
      metric := g
      isData := hdata.elim fun _ h => h.1
      meetsEveryRegion := hmeet
      disjoint_closure := hdis
      w_mem := fun m => image_mono (range_subset_iff.2 A.w_mem) (hw (mem_range_self m)) }
  let c : ClassCorrespondence D D' σ :=
    { gen := Transport.generatorMap ha hb
      cls := fun x y => Transport.classMap ha hb x.1 y.1
      isMaslovIndex_iff := fun φ μ => Transport.isMaslovIndex_classMap_iff ha hb φ μ
      isClassMultiplicity_iff := fun φ p n =>
        Transport.isClassMultiplicity_classMap_iff ha hb p φ n
      surjective := σ.surjective
      mem_offCurves_iff := mem_offCurves_iff_of_injective hσ hl hu }
  have hgen : ∀ x : D.Generator, x ∈ G ↔ c.gen x ∈ G' := fun x => by
    obtain ⟨p, hp⟩ := SymmetricProductSpace.mk_surjective x.1
    refine himg rfl x _ p hp.symm ?_
    show Transport.symMap σ x.1 = _
    rw [← hp, Transport.symMap_mk]
    rfl
  obtain ⟨J, hJ⟩ := exists_isPlusRegular A
  set Φ := realDiffeomorph (Transport.symMap (d := D.d) σ)
  have hK : IsPlusRegular A' (pullbackPath Φ.symm J) := ⟨hpath J hJ.1, fun a b φ v hv hnc =>
    Transport.isRegularDisc_image ha hb hJ.2 hv hnc⟩
  refine ⟨c, A, J, A', pullbackPath Φ.symm J, hgen, hJ, hK, fun os' => ?_⟩
  -- the system pulled back to the paths of the data, extended to all tamed paths
  have hα := Sutured.image_torus_symMap (σ := σ) ha
  have hβ := Sutured.image_torus_symMap (σ := σ) hb
  have hP : MapsTo (pullbackPath Φ.symm) {J | A.IsPath J}
      {L | IsTamedPath (torus (range ∘ lo)) (torus (range ∘ up)) L} :=
    fun L hL => Signs.isTamedPath_of_isPath (A := A') (hpath L hL)
  have hPc : ContinuousOn (pullbackPath Φ.symm) {J | A.IsPath J} := fun L hL =>
    (tendsto_pullbackPath Φ.symm hL.1).mono_left (nhdsWithin_mono _ fun _ h => h.1)
  have hPi : ∀ L ∈ {J | A.IsPath J}, Intertwines Φ L (pullbackPath Φ.symm L) :=
    fun L _ => (intertwines_pullbackPath Φ.symm L).symm
  obtain ⟨os, hos⟩ := exists_tamedExtension (Sutured.pullbackOrientation hα hβ hP hPc hPi os')
  refine ⟨os, fun ho => ho.of_biholomorph σ hα hβ fun x y φ r b hr hb => ?_, fun a _ b _ φ _ =>
    (Signs.Degeneration.finsum_diskSign_pullbackOrientation hα hβ hP hPc hPi os' hJ.1 (x := a)
      (y := b) (x' := c.gen a) (y' := c.gen b) rfl rfl φ (φ' := c.cls a b φ) rfl).trans
        (finsum_mem_congr rfl fun O _ => (Signs.diskSign_eq_of_sign_eq hJ.1
          (Signs.isTamedPath_of_isPath hJ.1) (fun r b => hos φ J r b hJ.1) O).symm)⟩
  have hJ₀ : pullbackPath Φ.symm (complexPath D.d _) = complexPath D.d _ :=
    (eq_pullbackPath fun s p v => mfderiv_real_smul_I
      ((Transport.symMap (d := D.d) σ).symm.contMDiff.mdifferentiable (by simp) p) v).symm
  refine (hos φ _ r b A.toNearlySymmetricData.isPath_complexStructurePath hr hb).trans ?_
  exact congrArg (fun L => os'.sign (x := Sutured.intersectionImage hα hβ x)
    (y := Sutured.intersectionImage hα hβ y) (Sutured.classImage hα hβ rfl rfl φ) L
      (Sutured.pushRep Φ r) b) hJ₀

/-- **One line along a biholomorphism**, with any basepoints: every system of the second diagram has
a partner of the first, with the same lines.  The partner of a coordinate system is one. -/
theorem exists_hasLineOn_of_biholomorph {D D' : PointedDiagram} (hk : D.k = 1) (hk' : D'.k = 1)
    (σ : D.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ D'.Surface)
    (hl : range (fun i => range (σ ∘ D.lower i)) = range (range ∘ D'.lower))
    (hu : range (fun i => range (σ ∘ D.upper i)) = range (range ∘ D'.upper))
    {G : Set D.Generator} {G' : Set D'.Generator} (himg : IsImageSet σ G G')
    (hG : IsClassClosed D G) (hs : HasStrongDomainAntichain D G) {q : Fin l → D.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (u : Fin l → R)
    (os' : TamedSystem D') : ∃ os : TamedSystem D,
      (IsCoordinateSystem os' → IsCoordinateSystem os) ∧
        ∀ χ : R →+* ℤ, HasLineOn os χ G q u → HasLineOn os' χ G' (σ ∘ q) u := by
  have hoff := mem_offCurves_iff_of_injective (D := D) (D' := D') σ.injective hl hu
  have hw := (hoff _).2 (D.w_notMem ⟨0, hk ▸ one_pos⟩)
  obtain ⟨c, A, J, A', J', hgen, hJ, hJ', h⟩ := exists_hasSameCounts_of_biholomorph
    (D' := D'.atPoint hk' hw) σ hl hu (range_subset_iff.2 fun _ => ⟨_, mem_range_self _, rfl⟩) himg
  obtain ⟨os, ho, hcount⟩ := h os'
  exact ⟨os, ho, fun χ hχ => .of_atPoint hk' (c.isClassClosed hgen hG)
    (c.hasStrongDomainAntichain hgen hs) (fun i => (hoff _).2 (hq i))
      ((c.hasLineOn_iff (D' := D'.atPoint hk' hw) hk hG hs hq hk' hgen hJ hJ' hcount).2 hχ)⟩

/-- **One line along a diffeomorphism** that keeps the orientation and the circles, with any
basepoints: every system of the second diagram has a partner of the first, with the same lines.  The
partner of a coordinate system is one. -/
theorem exists_hasLineOn_of_diffeomorph {P P' : PointedDiagram} (hk : P.k = 1) (hk' : P'.k = 1)
    (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface) (he : IsOrientationPreservingOn e univ)
    (hl : range (fun i => range (e ∘ P.lower i)) = range (range ∘ P'.lower))
    (hu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ P'.upper))
    {V : Set P.Generator} {G : Set P'.Generator} (himg : IsImageSet e V G)
    (hV : IsClassClosed P V) (hs : HasStrongDomainAntichain P V) {q : Fin l → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) (u : Fin l → R)
    (os' : TamedSystem P') : ∃ os : TamedSystem P,
      (IsCoordinateSystem os' → IsCoordinateSystem os) ∧
        ∀ χ : R →+* ℤ, HasLineOn os χ V q u → HasLineOn os' χ G (e ∘ q) u := by
  have hm : (0 : ℕ) < P.k := by omega
  have hp := (mem_offCurves_iff_of_injective e.injective hl hu _).2 (P.w_notMem ⟨0, hm⟩)
  have he' : P.IsPointedDiffeomorphism (P'.atPoint hk' hp) e := by
    refine ⟨he, hl, hu, Set.ext fun z => ⟨?_, ?_⟩⟩
    · rintro ⟨_, ⟨m, rfl⟩, rfl⟩
      exact ⟨⟨0, hk' ▸ one_pos⟩, congrArg (e ∘ P.w) (Fin.ext (by omega))⟩
    · rintro ⟨_, rfl⟩
      exact mem_image_of_mem e (mem_range_self _)
  let F := Beltrami.Deformation.ofDiffeomorph e he
  obtain ⟨σ₀, hσ₀, -, -, -⟩ := F.exists_biholomorph_diagramAt_zero
    (show F.weight 0 = 0 from Real.smoothTransition.zero)
  obtain ⟨σ₁, hσ₁, hl₁, hu₁, -⟩ := Beltrami.Deformation.exists_biholomorph_diagramAt_one
    (D₁ := P'.atPoint hk' hp) e he'
    (show (Beltrami.Deformation.ofDiffeomorph e he'.1).weight 1 = 1 from Real.smoothTransition.one)
  have hst (t : ℝ) : HasStrongDomainAntichain (F.diagramAt t) (deformedSet F V t) :=
    hs.pushforward _ (F.isOrientationPreservingOn_fromBase t)
      (mem_iff_pushGenerator_mem_deformedSet F V t)
  have hqt (t : ℝ) (i : Fin l) : (F.toBase t).symm (q i) ∈
      offCurves (range ∘ (F.diagramAt t).lower) (range ∘ (F.diagramAt t).upper) :=
    mem_offCurves_pushforward _ (F.isOrientationPreservingOn_fromBase t) (hq i)
  have hσ : ⇑σ₀.symm = (F.toBase 0).symm := funext fun p => σ₀.injective
    ((σ₀.apply_symm_apply p).trans ((hσ₀ _).trans ((F.toBase 0).apply_symm_apply p)).symm)
  have hσe : ⇑σ₁ ∘ (F.toBase 1).symm ∘ q = e ∘ q := funext fun i =>
    (hσ₁ _).trans (congrArg e ((F.toBase 1).apply_symm_apply (q i)))
  obtain ⟨os₁, h1, h1'⟩ := exists_hasLineOn_of_biholomorph (D := F.diagramAt 1) (D' := P') hk hk' σ₁
    hl₁ hu₁ (G := deformedSet F V 1) (G' := G) (fun hd x y p hx hy => by
      obtain ⟨x₀, rfl⟩ := (P.pushGenerator (F.toBase 1).symm
        (F.isOrientationPreservingOn_fromBase 1)).surjective x
      rw [← mem_iff_pushGenerator_mem_deformedSet F V 1 x₀]
      refine himg hd x₀ y (fun i => F.toBase 1 (p i)) ?_ (hy.trans ?_)
      · refine ((symmetricHomeomorph (F.toBase 1)).apply_symm_apply x₀.1).symm.trans ?_
        exact (congrArg (symmetricMap (F.toBase 1)) hx).trans (symmetricMap_mk _ _)
      · exact congrArg SymmetricProductSpace.mk (funext fun i => hσ₁ _))
    (isClassClosed_deformedSet F hV 1) (hst 1) (hqt 1) u os'
  obtain ⟨os₀, h0, h0'⟩ := exists_hasLineOn_deformedSet F hk hV hs hq u 0 1 os₁
  obtain ⟨os, h2, h2'⟩ := exists_hasLineOn_of_biholomorph (D := P) (D' := F.diagramAt 0) hk hk
    σ₀.symm (by rw [hσ]; rfl) (by rw [hσ]; rfl) (G := V) (G' := deformedSet F V 0)
    (fun hd x y p hx hy => by
      rw [mem_iff_pushGenerator_mem_deformedSet F V 0 x]
      refine iff_of_eq (congrArg (· ∈ deformedSet F V 0) (Subtype.ext ?_))
      show symmetricMap (F.toBase 0).symm x.1 = y.1
      rw [hx, hy, symmetricMap_mk, hσ]
      rfl) hV hs hq u os₀
  exact ⟨os, h2 ∘ h0 ∘ h1, fun χ h => hσe ▸ h1' χ (h0' χ (hσ ▸ h2' χ h))⟩

section

variable {P P' : PointedDiagram} (hk : P.k = 1) (hk' : P'.k = 1) (hadm : P.IsAdmissible)
  (e : P.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P'.Surface) (he : IsOrientationPreservingOn e univ)
  (hl : range (fun i => range (e ∘ P.lower i)) = range (range ∘ P'.lower))
  (hu : range (fun i => range (e ∘ P.upper i)) = range (range ∘ P'.upper))

include hk hk' hadm he hl hu in
/-- **One line at a regular path of one diagram gives one at generic paths of another** with the
circles carried by a diffeomorphism and any basepoint: every system has a partner with the same
characters.  The partner of a coordinate system is one. -/
theorem exists_hasOneLine_partner {q : Fin l → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) (u : Fin l → R)
    {A : AnalyticData P} {x : P.Generator} (hx : IsTorsionAt P x) {G : Set P'.Generator}
    (hG : IsImageSet e (part P x) G) (A' : AnalyticData P') (os' : TamedSystem P') :
    ∃ os : TamedSystem P, (IsCoordinateSystem os' → IsCoordinateSystem os) ∧
      ∀ (J : PlusPath P) (χ : R →+* ℤ), IsPlusRegular A J →
        (∀ [Fintype (part P x)], HasOneLine χ (signedTwistedMatrix os J q u (part P x))) →
          A'.HoldsForGenericPath fun J => ∀ [Fintype G],
            HasOneLine χ (signedTwistedMatrix (S := P'.Surface) os' J (e ∘ q) u G) := by
  have hV := isClassClosed_part hk x
  have hs := hasStrongDomainAntichain_of_isGradedSet hk hadm (isGradedSet_part hx)
  obtain ⟨os, ho, h⟩ := exists_hasLineOn_of_diffeomorph hk hk' e he hl hu hG hV hs hq u os'
  refine ⟨os, ho, fun J χ hJ hχ => ?_⟩
  obtain ⟨W, hW, hd, hreg⟩ := holdsForGenericPath_isPlusRegular A'
  exact ⟨W, hW, hd, fun K hK => h χ (.of_path hk hV hs hq hJ hχ) A' _ (hreg K hK)⟩

include hk hk' hadm he hl hu in
/-- **One line at generic paths of one diagram gives one line at those of another** with the circles
carried by a diffeomorphism and any basepoint, with one character for each system. -/
theorem exists_forall_hasOneLine {q : Fin l → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) (u : Fin l → R)
    {A : AnalyticData P} (h : A.HoldsForGenericPath (HasLinesAt P q u)) {x : P.Generator}
    (hx : IsTorsionAt P x) {G : Set P'.Generator} (hG : IsImageSet e (part P x) G)
    (A' : AnalyticData P') (os : TamedSystem P') :
    ∃ χ : R →+* ℤ, A'.HoldsForGenericPath fun J => ∀ [Fintype G],
      HasOneLine χ (signedTwistedMatrix (S := P'.Surface) os J (e ∘ q) u G) := by
  obtain ⟨J, hJ, hJl⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
    (holdsForGenericPath_isPlusRegular A) h
  obtain ⟨os₀, -, h₀⟩ := exists_hasOneLine_partner hk hk' hadm e he hl hu hq u (A := A) hx hG
    A' os
  have := P.finite_generator
  have hf := Fintype.ofFinite (part P x)
  exact (hJl os₀ x hx).imp fun χ hχ => h₀ J χ hJ fun {hf'} => Subsingleton.elim hf hf' ▸ hχ

/-- At the path `J` every torsion part has one line for the coordinate systems, on which the
variables `u` act trivially. -/
def HasCoordinateLinesAt (D : PointedDiagram) (q : Fin l → D.Surface) (u : Fin l → R)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)) : Prop :=
  ∀ os : TamedSystem D, IsCoordinateSystem os → ∀ x : D.Generator, IsTorsionAt D x →
    ∀ [Fintype (part D x)], ∃ χ : R →+* ℤ, (∀ i, χ (u i) = 1) ∧
      HasOneLine χ (signedTwistedMatrix os J q u (part D x))

include hk hk' hadm he hl hu in
/-- **One line of coordinate systems** at generic paths of one diagram gives one at those of
another, with the same values at the variables. -/
theorem exists_hasOneLine_of_isCoordinateSystem {q : Fin l → P.Surface}
    (hq : ∀ i, q i ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) (u : Fin l → R)
    {A : AnalyticData P} (h : A.HoldsForGenericPath (HasCoordinateLinesAt P q u)) {x : P.Generator}
    (hx : IsTorsionAt P x) {G : Set P'.Generator} (hG : IsImageSet e (part P x) G)
    (A' : AnalyticData P') {os : TamedSystem P'} (hos : IsCoordinateSystem os) :
    ∃ χ : R →+* ℤ, (∀ i, χ (u i) = 1) ∧ A'.HoldsForGenericPath fun J => ∀ [Fintype G],
      HasOneLine χ (signedTwistedMatrix (S := P'.Surface) os J (e ∘ q) u G) := by
  obtain ⟨J, hJ, hJl⟩ := A.toNearlySymmetricData.exists_of_holdsForGenericPath
    (holdsForGenericPath_isPlusRegular A) h
  obtain ⟨os₀, ho, h₀⟩ := exists_hasOneLine_partner hk hk' hadm e he hl hu hq u (A := A) hx hG
    A' os
  have := P.finite_generator
  have hf := Fintype.ofFinite (part P x)
  exact (hJl os₀ (ho hos) x hx).imp fun χ hχ => ⟨hχ.1, h₀ J χ hJ fun {hf'} =>
    Subsingleton.elim hf hf' ▸ hχ.2⟩

end

end FloerTheory.TwistedInfinity

end
