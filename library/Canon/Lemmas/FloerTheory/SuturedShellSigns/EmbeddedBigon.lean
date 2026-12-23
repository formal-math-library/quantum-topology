/-
Lemmas only: the sign of a bigon of the plane embedded in a manifold.
-/
import Canon.Lemmas.FloerApplications.Sutured.EmbeddingPullback
import Canon.Lemmas.FloerAnalysis.Orientation.Model.Bigon
import Canon.Lemmas.FloerAnalysis.Stab.DiscAvoidance
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath

/-!
# An embedded bigon

An open set `W` of the plane that holds the closed upper half disk is embedded in a manifold,
the real axis and the punctured unit circle go to the traces of two subsets, and multiplication by
`i` to an almost complex path.  The image of the bigon is then a rigid disk, and every coherent
system of orientations gives it the sign `1` or `-1`.

## Main definitions and results

* `FloerTheory.SuturedShellSigns.EmbeddedBigon.disk`: the bigon in the open set.
* `FloerTheory.SuturedShellSigns.EmbeddedBigon.exists_hasDiskSign`: the sign of its image.
* `FloerTheory.SuturedShellSigns.EmbeddedBigon.diskSign_eq_one_or`: the sign is `1` or `-1`.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter TopologicalSpace HeegaardFloer HeegaardFloer.ModuliTransport
  HeegaardFloer.PlaneModel FloerAnalysis FloerAnalysis.Orientation FarFloer.Sutured

noncomputable section

namespace FloerTheory.SuturedShellSigns.EmbeddedBigon

/-- The open set holds the bigon. -/
def Holds (W : Opens (Fin 1 → ℂ)) : Prop :=
  ∀ z : closedBall (0 : ℂ) 1, planeDisk bigonDisk z ∈ W

variable {W : Opens (Fin 1 → ℂ)} (hW : Holds W)

/-- The bigon in the open set. -/
def disk : C(closedBall (0 : ℂ) 1, W) :=
  ⟨fun z => ⟨planeDisk bigonDisk z, hW z⟩, (planeDisk bigonDisk).continuous.subtype_mk _⟩

/-- The first corner. -/
def start : ↥(((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus ∩
    ((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) :=
  ⟨⟨bigonStart, by
    rw [show (bigonStart : Fin 1 → ℂ) = planeDisk bigonDisk ⟨-Complex.I, by simp⟩ from
      (isWhitneyDisk_planeDisk_bigonDisk.1 _ rfl).symm]
    exact hW _⟩, bigonStart.2⟩

/-- The second corner. -/
def finish : ↥(((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus ∩
    ((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) :=
  ⟨⟨bigonEnd, by
    rw [show (bigonEnd : Fin 1 → ℂ) = planeDisk bigonDisk ⟨Complex.I, by simp⟩ from
      (isWhitneyDisk_planeDisk_bigonDisk.2.1 _ rfl).symm]
    exact hW _⟩, bigonEnd.2⟩

theorem isWhitneyDisk_disk :
    IsWhitneyDisk (((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus)
      (((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) (start hW : W) (finish hW : W)
      (disk hW) :=
  ⟨fun z hz => Subtype.ext (isWhitneyDisk_planeDisk_bigonDisk.1 z hz),
    fun z hz => Subtype.ext (isWhitneyDisk_planeDisk_bigonDisk.2.1 z hz),
    fun z h1 h2 => isWhitneyDisk_planeDisk_bigonDisk.2.2.1 z h1 h2,
    fun z h1 h2 => isWhitneyDisk_planeDisk_bigonDisk.2.2.2 z h1 h2⟩

/-- Its class. -/
def diskClass : WhitneyClass (((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus)
    (((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) (start hW : W) (finish hW : W) :=
  Quot.mk _ ⟨disk hW, isWhitneyDisk_disk hW⟩

theorem disk_mem : disk hW ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (restrictPath W standardStructure)
    (((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus)
    (((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) (start hW : W) (finish hW : W)
    (diskClass hW) :=
  ⟨ComplexStructurePath.isAlmostComplexPath_smul_I, isWhitneyDisk_disk hW, rfl,
    (isHolomorphicDisk_inclDisk (disk hW)).1 planeDisk_bigonDisk_mem.2.2.2⟩

/-- **In the open set every system gives the bigon one sign.** -/
theorem existsUnique_sign {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) W)}
    (o : CoherentOrientation 𝒥 (((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus)
      (((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus))
    (hJ : restrictPath W standardStructure ∈ 𝒥) :
    ∃! ε : ℤ, o.HasDiskSign (x := start hW) (y := finish hW) (restrictPath W standardStructure)
      (diskClass hW) {v | IsTranslate (disk hW) v} ε := by
  set r : StripRep 1 W := (fun p => diskExtension (disk hW) (stripPoint p), bigonRep.2) with hr_def
  have heq : ∀ p ∈ strip, (r.map p : Fin 1 → ℂ) = bigonRep.map p := fun p hp =>
    (MaslovTransport.diskExtension_comp (inclMap W) (disk hW) _).symm.trans
      (bigonMap_stripPoint hp).symm.symm
  have hr : r.IsOver (diskClass hW) := isOver_of_eqOn (x := (start hW : W)) (y := (finish hW : W))
    isSmoothlyOver_bigonRep.1 (isWhitneyDisk_disk hW) rfl heq rfl fun _ _ => rfl
  have hnhds : ∀ {p : ℝ × ℝ}, p ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) →
      (inclRep r).map =ᶠ[𝓝 p] bigonRep.map := fun hp =>
    eventually_of_mem (mem_of_superset ((isOpen_Ioo.prod isOpen_univ).mem_nhds hp)
      (prod_mono Ioo_subset_Icc_self Subset.rfl)) fun q hq => heq q hq
  have hop : (inclRep r).operator standardStructure =
      bigonRep.operator standardStructure := by
    funext ξ p
    by_cases hp : p ∈ strip
    · exact operator_congr_map (r := inclRep r) (r₁ := bigonRep) (heq p hp) rfl _ ξ
    · simp only [StripRep.operator, if_neg hp]
  have hlin : r.IsLinearization (restrictPath W standardStructure) := by
    refine (isLinearization_inclRep standardStructure).1 fun ξ hξ p hp => ?_
    have he := hnhds hp
    rw [hop, show (inclRep r).frame p = bigonRep.frame p from rfl]
    refine (isLinearization_bigonRep ξ hξ p hp).trans ?_
    have h1 : (fun p' => (inclRep r).frameInChart (bigonRep.map p) p' (ξ p')) =ᶠ[𝓝 p]
        fun p' => bigonRep.frameInChart (bigonRep.map p) p' (ξ p') := he.mono fun q hq =>
      DFunLike.congr_fun (frameInChart_congr_map hq rfl _) _
    have h2 : (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) ((inclRep r).map p'))
        =ᶠ[𝓝 p] fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) (bigonRep.map p') :=
      he.mono fun q hq => by simp only [hq]
    rw [he.self_of_nhds, h1.fderiv_eq, h2.fderiv_eq]
  have hvel : r.IsTranslationVelocity (restrictPath W standardStructure) bigonVelocity := by
    refine isTranslationVelocity_inclRep.1
      ⟨fun p hp => ?_, by rw [hop]; exact isTranslationVelocity_bigon.2⟩
    have h2 : (fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) ((inclRep r).map p'))
        =ᶠ[𝓝 p] fun p' => extChartAt 𝓘(ℝ, Fin 1 → ℂ) (bigonRep.map p) (bigonRep.map p') :=
      (hnhds hp).mono fun q hq => by simp only [hq]
    rw [(hnhds hp).self_of_nhds, h2.fderiv_eq]
    exact isTranslationVelocity_bigon.1 p hp
  have hop' : r.operator (restrictPath W standardStructure) =
      bigonRep.operator standardStructure := hop
  refine existsUnique_hasDiskSign o hJ (disk_mem hW) r (isSmoothlyOver_of_isOver hr)
    (fun _ _ => rfl) hlin bigonVelocity_mem hvel bigonVelocity_ne_zero ?_ ?_ <;>
  rw [hop']
  exacts [bigon_rigid.1, bigon_rigid.2]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] {V : Opens X}
  {Δ : W ≃ₘ^∞⟮𝓘(ℝ, Fin 1 → ℂ), 𝓘(ℝ, Fin 1 → ℂ)⟯ V} {Tα Tβ : Set X}
  (hα : Δ '' (((↑) : W → Fin 1 → ℂ) ⁻¹' realAxisTorus) = ((↑) : V → X) ⁻¹' Tα)
  (hβ : Δ '' (((↑) : W → Fin 1 → ℂ) ⁻¹' puncturedCircleTorus) = ((↑) : V → X) ⁻¹' Tβ)
  {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X)} {J : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) X}
  (hJ : J ∈ 𝒥) (hac : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ) J)
  (hi : Intertwines Δ (restrictPath W standardStructure) (restrictPath V J))

include hα hβ hac hi in
/-- The image of the bigon is a disk of the moduli space of its class. -/
theorem embDisk_mem : embDisk Δ (disk hW) ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) J Tα Tβ
    (embPoint hα hβ (start hW) : X) (embPoint hα hβ (finish hW))
    (embClass hα hβ (diskClass hW)) := by
  obtain ⟨hac₀, hd, -, hol⟩ := disk_mem hW
  exact inclDisk_mem_moduliSpace hac
    (x := intersectionImage hα hβ (start hW)) (y := intersectionImage hα hβ (finish hW))
    ⟨isAlmostComplexPath_of_intertwines hi hac₀,
      MaslovTransport.isWhitneyDisk_comp (Δ.toHomeomorph : C(W, V))
        (mapsTo_iff_image_subset.2 hα.le) (mapsTo_iff_image_subset.2 hβ.le) rfl rfl hd, rfl,
      isHolomorphicDisk_comp hi hol⟩

include hJ hac hi in
/-- **The image of the bigon has a sign**, `1` or `-1`, in every system. -/
theorem exists_hasDiskSign (o : CoherentOrientation 𝒥 Tα Tβ) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ o.HasDiskSign (x := embPoint hα hβ (start hW))
      (y := embPoint hα hβ (finish hW)) J (embClass hα hβ (diskClass hW))
      {v | IsTranslate (embDisk Δ (disk hW)) v} ε := by
  set J₀ := restrictPath W standardStructure
  have hP : MapsTo (fun _ : EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) W => J) {J₀} 𝒥 := fun _ _ => hJ
  have hPi : ∀ K ∈ ({J₀} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) W)),
      Intertwines Δ K (restrictPath V J) := fun K hK => by rw [show K = J₀ from hK]; exact hi
  obtain ⟨ε, hε, -⟩ := existsUnique_sign hW
    (embeddingOrientation hα hβ hP continuousOn_const (fun _ _ => hac) hPi o) rfl
  have h := (hasDiskSign_embedding_iff hα hβ hP continuousOn_const (fun _ _ => hac) hPi o rfl
    (disk_mem hW)).1 hε
  refine ⟨ε, ?_, h⟩
  obtain ⟨hJ', -, u, -, r, b, hr, -, -, -, -, hb, -, rfl⟩ := h
  exact o.sign_eq_one_or _ J r b hJ' hr.1 hb

include hα hβ hJ hac hi in
/-- **An orbit through the image of the bigon has the sign `1` or `-1`.** -/
theorem diskSign_eq_one_or (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)}
    (hx : (x : X) = Δ (start hW : W)) (hy : (y : X) = Δ (finish hW : W))
    {φ : WhitneyClass Tα Tβ (x : X) y} {O : Set C(closedBall (0 : ℂ) 1, X)}
    (hO : O ∈ unparametrizedModuli 𝓘(ℝ, Fin 1 → ℂ) J Tα Tβ (x : X) y φ)
    (hu : embDisk Δ (disk hW) ∈ O) :
    o.diskSign J φ O = 1 ∨ o.diskSign J φ O = -1 := by
  obtain rfl : x = embPoint hα hβ (start hW) := Subtype.ext hx
  obtain rfl : y = embPoint hα hβ (finish hW) := Subtype.ext hy
  obtain ⟨ε, hε, h⟩ := exists_hasDiskSign hW hα hβ hJ hac hi o
  obtain ⟨u, -, rfl⟩ := id hO
  obtain ⟨τ, hτ⟩ := GLUB.exists_translate_eq hu
  have e : {v | IsTranslate u v} = {v | IsTranslate (embDisk Δ (disk hW)) v} := by
    ext v
    exact ⟨fun hv => hu.symm.trans hv, fun hv => hu.trans hv⟩
  rw [e] at hO ⊢
  obtain rfl : φ = embClass hα hβ (diskClass hW) :=
    FloerAnalysis.Stab.eq_of_mem_unparametrizedModuli hO
      ⟨_, embDisk_mem hW hα hβ hac hi, rfl⟩
  unfold CoherentOrientation.diskSign
  by_cases h1 : o.HasDiskSign (x := embPoint hα hβ (start hW))
      (y := embPoint hα hβ (finish hW)) J (embClass hα hβ (diskClass hW))
      {v | IsTranslate (embDisk Δ (disk hW)) v} 1
  · exact Or.inl (if_pos h1)
  · rw [if_neg h1]
    rcases hε with rfl | rfl
    · exact absurd h h1
    · exact Or.inr (if_pos h)

end FloerTheory.SuturedShellSigns.EmbeddedBigon
