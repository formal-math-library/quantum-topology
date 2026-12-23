/-
Every neck of a stabilised sphere is long.
-/
import Canon.FloerAnalysis.Naturality.System
import Canon.Lemmas.FurtherTheory.FloerNaturality.LowContinuation.CarriedTransversality
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.CarriedDiscs
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SphereTorus
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.SteepDatum
import Canon.Lemmas.FurtherTheory.FloerNaturality.Placement.TorusDiscs
import Canon.Lemmas.HeegaardFloer.Conjugation.Vertices
import Canon.Lemmas.HeegaardFloer.PointTransverse

/-!
# The neck of a stabilised sphere

A stabilisation of a diagram of genus zero, at the centre of a coordinate onto the plane, is a torus
with two circles that cross once, for every neck. So there are no discs but constants and no classes
of index one, and every neck is long enough.

## Main results

* `FurtherTheory.FloerNaturality.Placement.eq_start_of_genus_eq_zero`: the discs are constant.
* `FurtherTheory.FloerNaturality.Placement.isLongNeck_of_genus_eq_zero`: the neck is long.
-/

open Set Topology Function Metric HeegaardFloer FloerAnalysis FloerAnalysis.StabilisationExample
  FloerTheory.StageEdges
open FloerAnalysis.AnalyticBridge (pointed data)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherTheory.FloerNaturality.Placement

/-- Without circles no class has index one. -/
theorem not_isMaslovIndex_one_of_isEmpty {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [Nonempty S] {d : ℕ} (hd : d = 0) {a b : Fin d → Set S}
    {x y : SymmetricProductSpace S d} (φ : WhitneyClass (torus a) (torus b) x y) :
    ¬ IsMaslovIndex a b φ 1 := by
  subst hd
  have := SphereDiagram.subsingleton_symmetricProduct S
  exact fun h => one_ne_zero ((PointModel.hasClassMaslovIndex_iff _ a b φ 1).1 h)

section Path

variable {S T S' : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  [TopologicalSpace T] [ChartedSpace ℂ T] [RiemannSurface T] [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S'] {d : ℕ}
  {z : OpenPartialHomeomorph S ℂ} {w : OpenPartialHomeomorph T ℂ} {ε : ℝ}
  {e₁ : OpenPartialHomeomorph S S'} {e₂ : OpenPartialHomeomorph T S'}

/-- On the sum of a sphere with a torus the path is the complex structure. -/
theorem steepPath_of_isEmpty [IsEmpty (Fin d)] (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
    (hw : closedBall (0 : ℂ) 1 ⊆ w.target) (hε : ε ∈ Ioo (0 : ℝ) (1 / 4))
    (h : IsPlumbing z w ε e₁ e₂)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (r : ℝ) (x : SymmetricProductSpace S' (d + 1)) (v : Fin (d + 1) → ℂ) :
    steepPath hz hw hε h J r x v = Complex.I • v :=
  Stab.splitPath_apply_of_eq _ _ _ (contMDiffOn_outerPart hz hε h).1
    (contMDiffOn_outerPart hz hε h).2
    (fun _ => ContinuousLinearMap.ext fun _ => Subsingleton.elim _ _) v

/-- A path that a biholomorphism intertwines with the complex structure is the complex structure. -/
theorem apply_eq_smul_I_of_intertwinesPaths {n n' : ℕ} (e : n' = n) {h : S ≃ₜ S'}
    (hh : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h) (hh' : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm)
    {J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
    (hJ : IntertwinesPaths h J J')
    (hI : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin n → ℂ), J r x v = Complex.I • v) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) (y : SymmetricProductSpace S' n') (w : Fin n' → ℂ) :
    J' r y w = Complex.I • w := by
  subst e
  obtain ⟨F, hF, hFJ⟩ := hJ
  let σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S' := ⟨h.toEquiv, (Transport.contMDiff_omega hh).of_le le_top,
    (Transport.contMDiff_omega hh').of_le le_top⟩
  let Ψ := ModuliTransport.realDiffeomorph (Transport.symMap (d := n') σ)
  obtain rfl : F = Ψ := eq_of_forall_carries hF fun x => (Conjugation.carries_iff_eq h x _).2 rfl
  obtain ⟨x, rfl⟩ := Ψ.surjective y
  obtain ⟨v, rfl⟩ := (Ψ.mfderivToContinuousLinearEquiv (by simp) x).surjective w
  exact (hFJ r hr x v).symm.trans ((congrArg _ (hI r hr x v)).trans
    (ModuliTransport.intertwines_smul_I (Transport.symMap (d := n') σ) r x v))

/-- A biholomorphism intertwines the complex structures, as paths. -/
theorem intertwinesPaths_of_eq_smul_I {n n' : ℕ} (e : n' = n) (σ : S ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ S')
    {J : ℝ → ∀ x : SymmetricProductSpace S n,
      TangentSpace 𝓘(ℝ, Fin n → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n → ℂ) x}
    {J' : ℝ → ∀ x : SymmetricProductSpace S' n',
      TangentSpace 𝓘(ℝ, Fin n' → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin n' → ℂ) x}
    (hJ : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin n → ℂ), J r x v = Complex.I • v)
    (hJ' : ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin n' → ℂ), J' r x v = Complex.I • v) :
    IntertwinesPaths σ J J' := by
  subst e
  refine ⟨Transport.symMap (d := n') σ,
    fun x => (Conjugation.carries_iff_eq σ.toHomeomorph x _).2 rfl, fun r hr x v => ?_⟩
  exact (congrArg _ (hJ r hr x v)).trans
    ((ModuliTransport.intertwines_smul_I (Transport.symMap (d := n') σ) r x v).trans
      (hJ' r hr _ _).symm)

end Path

variable {X : BasedThreeManifold} {D D' : AnalyticDiagram X.orientation}
  {z : OpenPartialHomeomorph D.Surface ℂ} {J : D.StructurePath}

attribute [local instance] TorusNeckSum.topology TorusNeckSum.chartedSpace
  TorusNeckSum.riemannSurface TorusNeckSum.nonempty

section Neck

variable (hg : D.genus = 0) (hzm : z ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω D.Surface)
  (hz : closedBall (0 : ℂ) 1 ⊆ z.target)
  (hdisj : Disjoint (z.symm '' closedBall 0 1)
    ((⋃ i, range (D.lower i)) ∪ (⋃ i, range (D.upper i)) ∪ {D.basepoint}))
  (hnear : ∀ p : Fin (D.genus + 1 - 1) → D.Surface,
    (∃ k, p k ∈ z.symm '' closedBall 0 1) → SymmetricProductSpace.mk p ∈ D.nearDiagonal)
  (hJ : IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J)
  (hsum : ∀ ε ∈ Ioo (0 : ℝ) 1, ∃ (e₁ : OpenPartialHomeomorph D.Surface AngleTorus)
    (e₂ : OpenPartialHomeomorph AngleTorus AngleTorus),
    IsPlumbing z torusCoordinate ε e₁ e₂ ∧ ∀ y, e₂ y = y)

include hsum

/-- The connected sum of a sphere with the torus is the torus with its two circles. -/
theorem exists_torus_connectedSum (ε : Ioo (0 : ℝ) (1 / 4)) :
    ∃ σ : (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus,
      σ '' ((steepDatum hzm hz hdisj hnear hJ).newPart ε '' range newLower) = range newLower ∧
      σ '' ((steepDatum hzm hz hdisj hnear hJ).newPart ε '' range newUpper) = range newUpper := by
  set K := steepDatum hzm hz hdisj hnear hJ
  have hp : IsPlumbing z torusCoordinate ε.1 (K.oldPart ε) (K.newPart ε) := K.isPlumbing ε
  obtain ⟨σ, hσ⟩ := exists_diffeomorph_torus hp
    (hsum ε.1 ⟨ε.2.1, ε.2.2.trans (by norm_num)⟩)
  have himg : ∀ A ⊆ range newLower ∪ range newUpper, σ '' (K.newPart ε '' A) = A := fun A hA => by
    refine (image_image σ (K.newPart ε) A).trans
      ((image_congr fun y hy => hσ y ?_).trans (image_id' A))
    rw [hp.2.1]
    exact fun hm => disjoint_left.1 disjoint_disc_circles (image_mono
      (closedBall_subset_closedBall (ε.2.2.le.trans (by norm_num))) hm) (hA hy)
  exact ⟨σ, himg _ subset_union_left, himg _ subset_union_right⟩

include hg

/-- **A stabilised sphere is the torus** with its two circles, and the path on it is the complex
structure. -/
theorem exists_torus_of_isPlacedBy {ε : Ioo (0 : ℝ) (1 / 4)} {J' : D'.StructurePath}
    {h : (steepDatum hzm hz hdisj hnear hJ).ConnectedSum ε ≃ₜ D'.Surface}
    (hgen : D'.genus = D.genus + 1) (hp : (steepDatum hzm hz hdisj hnear hJ).IsPlacedBy ε D' J' h) :
    ∃ σ : D'.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus,
      (∀ i, range newLower = σ '' range (D'.lower i)) ∧
      (∀ i, range newUpper = σ '' range (D'.upper i)) ∧
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ x (v : Fin (D'.genus + 1 - 1) → ℂ), J' r x v = Complex.I • v := by
  have hemp : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  let K := steepDatum hzm hz hdisj hnear hJ
  obtain ⟨σ, hl, hu⟩ := exists_torus_connectedSum hzm hz hdisj hnear hJ hsum ε
  obtain ⟨hh, hh', hJ', hlow, hupp, -⟩ := hp
  let σ' : D'.Surface ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ AngleTorus := Diffeomorph.trans
    ⟨h.symm.toEquiv, (Transport.contMDiff_omega hh').of_le le_top,
      (Transport.contMDiff_omega hh).of_le le_top⟩ σ
  have hcirc : ∀ (a : Fin (D'.genus + 1 - 1) → Circle → D'.Surface) (A : Set AngleTorus)
      (b : Fin (D.genus + 1 - 1) → Set D'.Surface), σ '' (K.newPart ε '' A) = A →
      range (range ∘ a) = insert (h ∘ K.newPart ε '' A) (range b) →
      ∀ i, A = σ' '' range (a i) := fun a A b hA hab i => by
    rw [range_eq_empty b] at hab
    have hi : range (a i) = h ∘ K.newPart ε '' A := by
      simpa using hab.le (mem_range_self i)
    rw [hi]
    refine hA.symm.trans ((image_image σ (K.newPart ε) A).trans (Eq.symm ?_))
    exact (image_image σ' (h ∘ K.newPart ε) A).trans
      (image_congr fun q _ => congrArg σ (h.symm_apply_apply _))
  exact ⟨σ', hcirc _ _ _ hl hlow, hcirc _ _ _ hu hupp, fun r hr x v =>
    apply_eq_smul_I_of_intertwinesPaths (by omega) hh hh' hJ' (fun r _ =>
      steepPath_of_isEmpty hz closedBall_subset_target ε.2 (torusNeckSum hzm hz ε).isPlumbing J r)
      hr x v⟩

variable {ε : ℝ} {J' : D'.StructurePath}
  (h : IsStretchedStabilisation (steepDatum hzm hz hdisj hnear hJ) ε D' J')

include h

/-- **The discs on a stabilised sphere are constant**, at a coordinate where the sums are tori. -/
theorem eq_start_of_genus_eq_zero {x y : SymmetricProductSpace D'.Surface (D'.genus + 1 - 1)}
    {φ : WhitneyClass (torus (range ∘ D'.lower)) (torus (range ∘ D'.upper)) x y}
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D'.Surface (D'.genus + 1 - 1))}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin (D'.genus + 1 - 1) → ℂ) J' (torus (range ∘ D'.lower))
      (torus (range ∘ D'.upper)) x y φ) (w : closedBall (0 : ℂ) 1) : u w = x := by
  obtain ⟨hgen, hε, h, hp⟩ := h
  obtain ⟨σ, hl, hu', hI⟩ := exists_torus_of_isPlacedBy hg hzm hz hdisj hnear hJ hsum hgen hp
  exact eq_start_of_torus (by omega) hl hu' hI hu w

/-- **Every neck of a stabilised sphere is long**, at a coordinate where the sums are tori. -/
theorem isLongNeck_of_genus_eq_zero
    (hJ' : IsNearlySymmetricPathFor SymmetricProductSpace.mk D'.nearDiagonal D'.metric J')
    (s : X.SpinClass) : IsLongNeck (steepDatum hzm hz hdisj hnear hJ) ε s J' := by
  have hemp : IsEmpty (Fin (D.genus + 1 - 1)) := ⟨fun i => absurd i.2 (by omega)⟩
  have : Fact (1 ≤ (3 : ℝ≥0∞)) := ⟨by norm_num⟩
  have hd' : 0 < D'.genus + 1 - 1 := by have := h.1; omega
  -- the discs of the stabilised diagram are constant, and so they are cut out transversally
  have hreg : HasRegularLowDiscs (range ∘ D'.lower) (range ∘ D'.upper)
      (torus (range ∘ D'.lower) ∩ torus (range ∘ D'.upper)) J' := fun x hx y hy _ _ _ _ =>
    isTransverseClass_of_isRegularDisc (D := pointed D' hd') (A := data D' hd') (p := 3)
      (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (by norm_num) ENNReal.ofNat_ne_top hJ'
      fun u hu ⟨z, z', hne⟩ => absurd
        ((eq_start_of_genus_eq_zero hg hzm hz hdisj hnear hJ hsum h hu z).trans
          (eq_start_of_genus_eq_zero hg hzm hz hdisj hnear hJ hsum h hu z').symm) hne
  obtain ⟨hgen, hε, c, hp⟩ := h
  obtain ⟨σ, hσl, hσu, hI⟩ := exists_torus_of_isPlacedBy hg hzm hz hdisj hnear hJ hsum hgen hp
  have : Subsingleton D.SymProduct := SymmetricProductSpace.mk_surjective.subsingleton
  refine ⟨⟨hgen, hε, c, hp⟩, hJ', fun ε' h0 hle => ?_⟩
  set δ : Ioo (0 : ℝ) (1 / 4) := ⟨ε', h0, hle.trans_lt hε.2⟩
  let K := steepDatum hzm hz hdisj hnear hJ
  obtain ⟨τ, hτl, hτu⟩ := exists_torus_connectedSum hzm hz hdisj hnear hJ hsum δ
  have hlow : ∀ i, K.lowerCurves δ i = K.newPart δ '' range K.lowerCircle :=
    Fin.cases rfl fun k => hemp.elim k
  have hupp : ∀ i, K.upperCurves δ i = K.newPart δ '' range K.upperCircle :=
    Fin.cases rfl fun k => hemp.elim k
  have hq : K.crossing ∈ range K.lowerCircle ∩ range K.upperCircle := K.inter_eq.ge rfl
  -- the only generator is the crossing
  have hgenr : ∀ {x : D.SymProduct} {x' : SymmetricProductSpace (K.ConnectedSum δ) (D.genus + 1)},
      K.AppendsCrossing δ id x x' →
        SymmetricProductSpace.mk (fun _ => K.newPart δ K.crossing) = x' := by
    rintro x _ ⟨p, ρ, -, rfl⟩
    refine congrArg SymmetricProductSpace.mk (funext fun i => ?_)
    show _ = (ρ i).elim _ _
    rw [Subsingleton.elim (ρ i) none]
    rfl
  have hreg' : HasRegularLowDiscs (K.lowerCurves δ) (K.upperCurves δ)
      {x' | ∃ x, K.AppendsCrossing δ id x x'} (K.path δ) := by
    have e : D.genus + 1 = D'.genus + 1 - 1 := by omega
    let F := (σ.trans τ.symm).toHomeomorph
    have himg : ∀ (A : Set D'.Surface) (B : Set (K.ConnectedSum δ)), τ '' B = σ '' A →
        B = F '' A := fun A B h => by
      rw [show F '' A = τ.symm '' (σ '' A) from image_comp τ.symm σ A, ← h]
      exact (τ.toEquiv.symm_image_image B).symm
    have hl := fun i => himg _ _ (hτl.trans (hσl i))
    have hu := fun i => himg _ _ (hτu.trans (hσu i))
    refine hasRegularLowDiscs_of_intertwinesPaths e (h := F) ((σ.trans τ.symm).mdifferentiable
      (by simp)) ((σ.trans τ.symm).symm.mdifferentiable (by simp))
      (intertwinesPaths_of_eq_smul_I e (σ.trans τ.symm) hI fun r _ => steepPath_of_isEmpty hz
        closedBall_subset_target δ.2 (torusNeckSum hzm hz δ).isPlumbing J r) hJ'.1
      (a := range ∘ D'.lower) (b := range ∘ D'.upper) (π := finCongr e) (ρ := finCongr e)
      (fun i => (hlow i).trans (hl _)) (fun i => (hupp i).trans (hu _)) ?_ hreg
    rintro x' ⟨x, hx⟩
    obtain rfl := hgenr hx
    exact ⟨SymmetricProductSpace.mk fun _ => F.symm (K.newPart δ K.crossing),
      ⟨⟨_, fun i => mem_image_equiv.1 ((hl i).le (mem_image_of_mem _ hq.1)), rfl⟩,
        ⟨_, fun i => mem_image_equiv.1 ((hu i).le (mem_image_of_mem _ hq.2)), rfl⟩⟩,
      _, finCongr e, rfl, congrArg SymmetricProductSpace.mk
        (funext fun _ => F.apply_symm_apply _)⟩
  have hmem : SymmetricProductSpace.mk (fun _ => K.newPart δ K.crossing) ∈
      torus (K.lowerCurves δ) ∩ torus (K.upperCurves δ) :=
    ⟨⟨_, fun i => hlow i ▸ mem_image_of_mem _ hq.1, rfl⟩,
      ⟨_, fun i => hupp i ▸ mem_image_of_mem _ hq.2, rfl⟩⟩
  refine ⟨δ, rfl, fun x _ y _ x' y' hx hy => ⟨fun φ _ _ _ =>
    PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ (by omega) J φ,
    hreg' x' ⟨_, hx⟩ y' ⟨_, hy⟩, ?_⟩⟩
  have h₁ : IsEmpty (IndexOneModuli (range ∘ D.lower) (range ∘ D.upper) J x.1 y.1) :=
    ⟨fun u => not_isMaslovIndex_one_of_isEmpty (by omega) u.1.1 u.1.2⟩
  have h₂ : IsEmpty (IndexOneModuli (K.lowerCurves δ) (K.upperCurves δ) (K.path δ) x' y') :=
    ⟨fun u => not_isMaslovIndex_one_of_torus (σ := τ) (by omega) (fun i => hlow i ▸ hτl.symm)
      (fun i => hupp i ▸ hτu.symm) (hgenr hx ▸ hmem) (hgenr hy ▸ hmem) u.1.1 u.1.2⟩
  exact ⟨.empty, h₁.elim⟩

end Neck

end FurtherTheory.FloerNaturality.Placement

end
