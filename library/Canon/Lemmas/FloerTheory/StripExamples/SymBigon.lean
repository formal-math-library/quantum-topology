/-
The strips between the real axis and the unit circle in the first symmetric product of the plane.
-/
import Canon.FloerAnalysis.Continuation
import Canon.Lemmas.FloerTheory.StripExamples.PlaneBigon
import Canon.Lemmas.FloerAnalysis.TR.DiskSpace
import Canon.Lemmas.HeegaardFloer.BigonCount
import Canon.Lemmas.HeegaardFloer.CapCount
import Canon.Lemmas.HeegaardFloer.ComplexTransport
import Canon.Lemmas.HeegaardFloer.FirstPower
import Canon.Lemmas.HeegaardFloer.ModuliTransport

/-!
# The bigon in the first symmetric product of the plane

The quotient map carries the plane to its first symmetric product biholomorphically.  So the
complex structure has, between the real axis and the unit circle without `-i`, infinitely many
strips in the class of the bigon, of index one, namely its translates, and in each class of index
zero no strip but a constant one.

## Main results

* `FloerTheory.StripExamples.exists_infinite_symBigon`: infinitely many strips of index one.
* `FloerTheory.StripExamples.finite_symBigon`: finitely many in each class of index zero.
-/

noncomputable section

open Set Metric HeegaardFloer HeegaardFloer.PlaneModel FloerAnalysis
open scoped Manifold ContDiff Topology

namespace FloerTheory.StripExamples

/-- The charts of the first power of the plane are the identity. -/
theorem chartedSpace_firstPower : FirstPower.chartedSpace ℂ = chartedSpaceSelf (Fin 1 → ℂ) := by
  have key : (OpenPartialHomeomorph.pi fun _ : Fin 1 => OpenPartialHomeomorph.refl ℂ) =
      OpenPartialHomeomorph.refl (Fin 1 → ℂ) := by
    ext <;> simp
  refine ChartedSpace.ext ?_ (funext fun _ => key)
  ext e
  constructor
  · rintro ⟨f, hf, rfl⟩
    have : f = fun _ => OpenPartialHomeomorph.refl ℂ := funext fun i => hf i (Set.mem_univ _)
    simp [this, key]
  · rintro rfl
    exact ⟨fun _ => OpenPartialHomeomorph.refl ℂ, fun i _ => rfl, key⟩

/-- The plane is its own first symmetric product. -/
def symPlane : (Fin 1 → ℂ) ≃ₘ^ω⟮𝓘(ℂ, Fin 1 → ℂ), 𝓘(ℂ, Fin 1 → ℂ)⟯ SymmetricProductSpace ℂ 1 where
  toEquiv := Equiv.ofBijective SymmetricProductSpace.mk
    ⟨FirstPower.mk_injective, SymmetricProductSpace.mk_surjective⟩
  contMDiff_toFun := by
    have h := FirstPower.contMDiff_mk (S := ℂ)
    rw [chartedSpace_firstPower] at h
    exact h
  contMDiff_invFun := by
    have h : @ContMDiff ℂ _ _ _ _ _ _ 𝓘(ℂ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) _ _ _ _ _ _ _
        𝓘(ℂ, Fin 1 → ℂ) (Fin 1 → ℂ) _ (FirstPower.chartedSpace ℂ) ω
        (Equiv.ofBijective SymmetricProductSpace.mk
          ⟨FirstPower.mk_injective, SymmetricProductSpace.mk_surjective (S := ℂ) (d := 1)⟩).symm :=
      @Diffeomorph.contMDiff_invFun ℂ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (FirstPower.chartedSpace ℂ) _ _
        _ _ (FirstPower.symmDiffeomorph ℂ)
    rw [chartedSpace_firstPower] at h
    exact h

/-- The complex structure of the first symmetric product, as a family over the strip. -/
abbrev symFamily : ℝ → ℝ → ∀ x : SymmetricProductSpace ℂ 1,
    TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x :=
  fun _ _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin 1 → ℂ)).restrictScalars ℝ

/-- It is a family of almost complex structures. -/
theorem isAlmostComplexFamily_symFamily :
    IsAlmostComplexFamily 𝓘(ℝ, Fin 1 → ℂ) symFamily := by
  have h := ComplexStructurePath.isAlmostComplexPath_smul_I (E := Fin 1 → ℂ)
    (X := SymmetricProductSpace ℂ 1)
  exact ⟨fun s hs _ => h.1 s hs, h.2.comp
    (((contDiff_fst.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (f := fun c : (ℝ × ℝ) × TangentBundle 𝓘(ℝ, Fin 1 → ℂ) (SymmetricProductSpace ℂ 1) =>
        (c.1.1, c.2))) fun c hc => ⟨hc.1.1, mem_univ _⟩⟩

/-- The intersection points are the images of those in the plane. -/
theorem exists_crossing {z : SymmetricProductSpace ℂ 1} (hz : z ∈ torus axis ∩ torus arc) :
    ∃ c : ℂ, (c = -1 ∨ c = 1) ∧ z = symPlane (fun _ => c) := by
  obtain ⟨⟨y, hy⟩, rfl⟩ : ∃ y : ↥(realAxisTorus ∩ puncturedCircleTorus), symPlane y.1 = z := by
    obtain ⟨y, hy⟩ := (ComplexTransport.generatorEquiv symPlane.toEquiv (fun _ => rfl) axis
      arc).surjective ⟨z, hz⟩
    exact ⟨y, congrArg Subtype.val hy⟩
  rw [realAxisTorus_inter_puncturedCircleTorus] at hy
  rcases hy with rfl | rfl
  · exact ⟨-1, Or.inl rfl, rfl⟩
  · exact ⟨1, Or.inr rfl, rfl⟩

/-- **Infinitely many strips of index one**: the translates of the bigon. -/
theorem exists_infinite_symBigon :
    ∃ x ∈ torus axis ∩ torus arc, ∃ y ∈ torus axis ∩ torus arc,
      ∃ φ : WhitneyClass (torus axis) (torus arc) x y,
        HasClassMaslovIndex SymmetricProductSpace.mk axis arc φ 1 ∧
          ¬ (continuationModuli 𝓘(ℝ, Fin 1 → ℂ) symFamily (torus axis) (torus arc) x y φ).Finite := by
  have hW := isWhitneyDisk_planeDisk_bigonDisk
  set e := symPlane.toHomeomorph
  set w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1) :=
    (e : C(Fin 1 → ℂ, SymmetricProductSpace ℂ 1)).comp (planeDisk bigonDisk) with hw
  have hmem : ∀ c : ℂ, c = -1 ∨ c = 1 → symPlane (fun _ => c) ∈ torus axis ∩ torus arc := by
    intro c hc
    have h : (fun _ : Fin 1 => c) ∈ realAxisTorus ∩ puncturedCircleTorus := by
      rw [realAxisTorus_inter_puncturedCircleTorus]
      rcases hc with rfl | rfl <;> simp
    exact (ComplexTransport.generatorEquiv symPlane.toEquiv (fun _ => rfl) axis arc ⟨_, h⟩).2
  refine ⟨_, hmem (-1) (Or.inl rfl), _, hmem 1 (Or.inr rfl),
    MaslovTransport.classEquiv e (fun _ => rfl) axis arc (fun _ => -1) (fun _ => 1)
      (Quot.mk _ ⟨_, hW⟩), (ComplexTransport.hasClassMaslovIndex_classEquiv_iff symPlane
        (fun _ => rfl) axis arc _ 1).2 ((hasClassMaslovIndex_bigon_iff _ 1).2 rfl), fun hfin => ?_⟩
  have hhol := ModuliTransport.isHolomorphicDisk_comp (ModuliTransport.intertwines_smul_I symPlane)
    isHolomorphicDisk_planeDisk_bigonDisk
  have hww : IsWhitneyDisk (torus axis) (torus arc) (e fun _ => -1) (e fun _ => 1) w :=
    MaslovTransport.isWhitneyDisk_comp _ (MaslovTransport.mapsTo_torus e (fun _ => rfl) axis)
      (MaslovTransport.mapsTo_torus e (fun _ => rfl) arc) rfl rfl hW
  have hJ := ComplexStructurePath.isAlmostComplexPath_smul_I (E := Fin 1 → ℂ)
    (X := SymmetricProductSpace ℂ 1)
  have htr : ∀ τ : ℝ, translate τ w ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ) symFamily (torus axis)
      (torus arc) (e fun _ => -1) (e fun _ => 1)
      (MaslovTransport.classEquiv e (fun _ => rfl) axis arc (fun _ => -1) (fun _ => 1)
        (Quot.mk _ ⟨_, hW⟩)) := fun τ => by
    obtain ⟨-, h1, h2, h3⟩ := translate_mem_moduliSpace (I := 𝓘(ℝ, Fin 1 → ℂ))
      (φ := Quot.mk _ ⟨w, hww⟩) ⟨hJ, hww, rfl, hhol⟩ τ
    exact ⟨isAlmostComplexFamily_symFamily, h1, h2, h3⟩
  have hne : ∃ z z', w z ≠ w z' :=
    ⟨⟨-Complex.I, by simp⟩, ⟨Complex.I, by simp⟩, fun h => by
      rw [hww.1 _ rfl, hww.2.1 _ rfl] at h
      have := congrFun (e.injective h) 0
      norm_num at this⟩
  have : T2Space (SymmetricProductSpace ℂ 1) := e.t2Space
  refine (infinite_range_of_injective (f := fun τ => translate τ w) fun τ σ h => ?_).mono
    (range_subset_iff.2 htr) hfin
  have h0 : translate (τ - σ) w = w := by
    have := congrArg (fun v => v.comp (diskShift (-σ))) h
    simp only [translate_eq_comp_diskShift, ContinuousMap.comp_assoc, ← diskShift_add] at this ⊢
    rw [add_neg_cancel, diskShift_zero, ContinuousMap.comp_id] at this
    rw [sub_eq_add_neg]
    exact this
  exact sub_eq_zero.1 (translate_free hne h0)

/-- **In a class of index zero every strip is constant**, so there is at most one. -/
theorem finite_symBigon {x y : SymmetricProductSpace ℂ 1} (hx : x ∈ torus axis ∩ torus arc)
    (hy : y ∈ torus axis ∩ torus arc) (φ : WhitneyClass (torus axis) (torus arc) x y)
    (hφ : HasClassMaslovIndex SymmetricProductSpace.mk axis arc φ 0) :
    (continuationModuli 𝓘(ℝ, Fin 1 → ℂ) symFamily (torus axis) (torus arc) x y φ).Finite := by
  obtain ⟨c, hc, rfl⟩ := exists_crossing hx
  obtain ⟨c', hc', rfl⟩ := exists_crossing hy
  set e := symPlane.toHomeomorph
  obtain ⟨ψ, rfl⟩ := (MaslovTransport.classEquiv e (fun _ => rfl) axis arc (fun _ => c)
    (fun _ => c')).surjective φ
  have hψ := (ComplexTransport.hasClassMaslovIndex_classEquiv_iff symPlane (fun _ => rfl) axis arc
    ψ 0).1 hφ
  obtain rfl : c' = c := by
    rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl
    · rfl
    · exact absurd ((hasClassMaslovIndex_bigon_iff ψ 0).1 hψ) (by norm_num)
    · exact absurd ((hasClassMaslovIndex_bigon_reversed_iff ψ 0).1 hψ) (by norm_num)
    · rfl
  refine Set.Subsingleton.finite fun u hu v hv => ?_
  have key : ∀ {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace ℂ 1)},
      w ∈ continuationModuli 𝓘(ℝ, Fin 1 → ℂ) symFamily (torus axis) (torus arc)
        (e fun _ => c') (e fun _ => c')
        (MaslovTransport.classEquiv e (fun _ => rfl) axis arc (fun _ => c') (fun _ => c') ψ) →
      ∀ z, w z = e fun _ => c' := by
    rintro w ⟨-, hW, -, hhol⟩ z
    set v := (e.symm : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp w
    obtain ⟨h1, h2, h3, h4⟩ : IsWhitneyDisk realAxisTorus puncturedCircleTorus (fun _ => c')
        (fun _ => c') v :=
      MaslovTransport.isWhitneyDisk_comp _
        (MaslovTransport.mapsTo_symm_torus e (fun _ => rfl) axis)
        (MaslovTransport.mapsTo_symm_torus e (fun _ => rfl) arc)
        (e.symm_apply_apply _) (e.symm_apply_apply _) hW
    have hv : IsHolomorphicDisk 𝓘(ℝ, Fin 1 → ℂ) standardStructure v :=
      ModuliTransport.isHolomorphicDisk_comp (ModuliTransport.intertwines_smul_I symPlane).symm hhol
    rw [← planeDisk_eval v] at hv
    let g : C(closedBall (0 : ℂ) 1, ℂ) := ⟨fun z => v z 0, by fun_prop⟩
    have hg : ∀ z : closedBall (0 : ℂ) 1, diskExtension g z = v z 0 := fun z => by
      rw [diskExtension_of_mem g z.2]; rfl
    have hm : ∀ z : ℂ, ‖z‖ = 1 → z ∈ closedBall (0 : ℂ) 1 := fun z hz =>
      mem_closedBall_zero_iff.2 hz.le
    have hI := hg ⟨-Complex.I, hm _ (by simp)⟩
    have hI' := hg ⟨Complex.I, hm _ (by simp)⟩
    rw [h1 ⟨-Complex.I, hm _ (by simp)⟩ rfl] at hI
    rw [h2 ⟨Complex.I, hm _ (by simp)⟩ rfl] at hI'
    have h := eq_of_corner (A := axis 0) (fun _ h => Or.inl h) (f := diskExtension g)
      (continuousOn_diskExtension g) ((isHolomorphicDisk_planeDisk_iff _).1 hv)
      (fun w hw hre => by rw [hg ⟨w, hm w hw⟩]; exact FirstPower.mem_torus_model_iff.1 (h3 _ hw hre))
      (fun w hw hre => by rw [hg ⟨w, hm w hw⟩]; exact FirstPower.mem_torus_model_iff.1 (h4 _ hw hre))
      (hI'.trans hI.symm) z z.2
    rw [hg z, hI] at h
    refine e.symm.injective (Eq.trans ?_ (e.symm_apply_apply _).symm)
    funext k
    rw [Subsingleton.elim k 0]
    exact h
  exact ContinuousMap.ext fun z => (key hu z).trans (key hv z).symm

end FloerTheory.StripExamples

end
