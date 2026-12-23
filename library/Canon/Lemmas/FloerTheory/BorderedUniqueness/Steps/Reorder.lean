/-
Discs, indices and hat differentials do not see the order of the circles.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.SymmetricMap
import Canon.Lemmas.FloerAnalysis.TR.DiscChart

/-!
# Reordered families

Two families that have the same sets in another order have the same torus, so the same discs and
classes; the indices, the multiplicities and the hat differential are the same.

## Main results

* `FloerTheory.BorderedUniqueness.torus_eq_of_perm`: the torus.
* `FloerTheory.BorderedUniqueness.isMaslovIndex_of_perm`: indices of the class of a disc.
* `FloerTheory.BorderedUniqueness.hatFloerDifferential_of_perm`: the differential.
* `FloerTheory.BorderedUniqueness.nearlySymmetricData_of_perm`: data of nearly symmetric structures.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set HeegaardFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b a' b' : Fin d → Set S} {π ρ : Equiv.Perm (Fin d)}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- The torus does not depend on the order. -/
theorem torus_eq_of_perm (ha : ∀ k, a' k = a (π k)) : torus a' = torus a := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p ∘ π.symm, fun k => ?_, Transport.mk_comp_perm p π.symm⟩
    have h := hp (π.symm k)
    rwa [ha, π.apply_symm_apply] at h
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p ∘ π, fun k => (ha k).symm ▸ hp (π k), Transport.mk_comp_perm p π⟩

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Nor does the union of both families. -/
theorem iUnion_union_eq_of_perm (hb : ∀ k, b' k = b (ρ k)) :
    ⋃ k, a k ∪ b' k = ⋃ k, a k ∪ b k := by
  simp only [iUnion_union_distrib, funext hb]
  rw [ρ.surjective.iUnion_comp b]

omit [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Nor the points off both families. -/
theorem offCurves_eq_of_perm (hb : ∀ k, b' k = b (ρ k)) : offCurves a b' = offCurves a b := by
  simp only [offCurves, curveUnion, funext hb]
  rw [ρ.surjective.iUnion_comp b]

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- Marks meet the same regions. -/
theorem meetsEveryRegion_of_perm (hb : ∀ k, b' k = b (ρ k)) {B : Set S}
    (h : MeetsEveryRegion a b B) : MeetsEveryRegion a b' B := by
  unfold MeetsEveryRegion
  rw [iUnion_union_eq_of_perm hb]
  exact h

/-- Data of nearly symmetric structures stay data. -/
theorem nearlySymmetricData_of_perm (hb : ∀ k, b' k = b (ρ k)) {B : Set S}
    {V : Set (SymmetricProductSpace S d)}
    {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : IsNearlySymmetric.Data SymmetricProductSpace.mk a b B V g) :
    IsNearlySymmetric.Data SymmetricProductSpace.mk a b' B V g := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1, by rwa [iUnion_union_eq_of_perm hb], ?_⟩
  rwa [show torus.model SymmetricProductSpace.mk b' = torus.model SymmetricProductSpace.mk b from
    torus_eq_of_perm hb]

/-- The symmetric map of the identity is the identity. -/
theorem symMap_refl_apply (x : SymmetricProductSpace S d) :
    Transport.symMap (Diffeomorph.refl 𝓘(ℂ) S ∞) x = x := by
  obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
  exact Transport.symMap_mk _ p

variable (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k))

include ha hb

/-- The Maslov indices of a disc. -/
theorem hasMaslovIndex_of_perm {x y : SymmetricProductSpace S d}
    {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {μ : ℤ}
    (h : HasMaslovIndex SymmetricProductSpace.mk a b x y u μ) :
    HasMaslovIndex SymmetricProductSpace.mk a' b' x y u μ := by
  have h1 := Transport.hasMaslovIndex_symMap (σ := Diffeomorph.refl 𝓘(ℂ) S ∞) (a' := a') (b' := b')
    (π := π) (ρ := ρ) (fun k => by simp [ha]) (fun k => by simp [hb]) h
  rw [symMap_refl_apply, symMap_refl_apply] at h1
  convert h1 using 1
  exact ContinuousMap.ext fun z => (symMap_refl_apply (u z)).symm

/-- The hat differential. -/
theorem hatFloerDifferential_of_perm {l : ℕ} (w : Fin l → S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (x y : ↥(torus a ∩ torus b)) (x' y' : ↥(torus a' ∩ torus b'))
    (hx : x'.1 = x.1) (hy : y'.1 = y.1) :
    hatFloerDifferential SymmetricProductSpace.mk a' b' w w J (Finsupp.single x' 1) y' =
      hatFloerDifferential SymmetricProductSpace.mk a b w w J (Finsupp.single x 1) y := by
  set σ := Diffeomorph.refl 𝓘(ℂ) S ∞
  have haσ : ∀ k, a' k = σ '' a (π k) := fun k => by simp [σ, ha]
  have hbσ : ∀ k, b' k = σ '' b (ρ k) := fun k => by simp [σ, hb]
  have hint : ModuliTransport.Intertwines
      (ModuliTransport.realDiffeomorph (Transport.symMap (d := d) σ)) J J := fun t z v => by
    have e : ⇑(ModuliTransport.realDiffeomorph (Transport.symMap (d := d) σ)) = id :=
      funext fun q => symMap_refl_apply q
    revert v
    generalize ⇑(ModuliTransport.realDiffeomorph (Transport.symMap (d := d) σ)) = f at e ⊢
    subst e
    intro v
    rw [mfderiv_id]
    rfl
  have hg : ∀ (z : ↥(torus a ∩ torus b)) (z' : ↥(torus a' ∩ torus b')), z'.1 = z.1 →
      Transport.generatorMap haσ hbσ z = z' :=
    fun z z' h => Subtype.ext ((symMap_refl_apply z.1).trans h.symm)
  have h := congrArg (fun c => c y') (Transport.hatFloerDifferential_conj haσ hbσ hint (w := w)
    (z := w) (w' := w) (z' := w) (by simp [σ]) (Finsupp.single x 1))
  have e1 := hg x x' hx
  have e2 := hg y y' hy
  simp only [Finsupp.domLCongr_single, e1] at h
  refine h.trans ?_
  rw [← e2]
  exact (Finsupp.equivMapDomain_apply _ _ _).trans
    (congrArg _ ((Transport.generatorMap haσ hbσ).symm_apply_apply y))

end FloerTheory.BorderedUniqueness

namespace FloerTheory.BorderedUniqueness

variable {X : Type*} [TopologicalSpace X] {T T' U U' : Set X} {x y : X}

/-- Classes are equal whichever of two equal pairs of sets bound the discs. -/
theorem whitneyClass_mk_eq (hT : T = T') (hU : U = U')
    {u v : C(Metric.closedBall (0 : ℂ) 1, X)} (hu : IsWhitneyDisk T U x y u)
    (hv : IsWhitneyDisk T U x y v) (hu' : IsWhitneyDisk T' U' x y u)
    (hv' : IsWhitneyDisk T' U' x y v)
    (h : (Quot.mk _ ⟨u, hu⟩ : WhitneyClass T U x y) = Quot.mk _ ⟨v, hv⟩) :
    (Quot.mk _ ⟨u, hu'⟩ : WhitneyClass T' U' x y) = Quot.mk _ ⟨v, hv'⟩ := by
  subst hT hU
  exact h

end FloerTheory.BorderedUniqueness

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b a' b' : Fin d → Set S} {π ρ : Equiv.Perm (Fin d)}
  (ha : ∀ k, a' k = a (π k)) (hb : ∀ k, b' k = b (ρ k))
  {x y : SymmetricProductSpace S d}
  {u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}

include ha hb

/-- The indices of the class of a disc. -/
theorem isMaslovIndex_of_perm (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu' : IsWhitneyDisk (torus a') (torus b') x y u) {μ : ℤ}
    (h : IsMaslovIndex a b (Quot.mk _ ⟨u, hu⟩) μ) : IsMaslovIndex a' b' (Quot.mk _ ⟨u, hu'⟩) μ := by
  obtain ⟨v, hv, hvu, hμ⟩ := h
  have hT := torus_eq_of_perm ha
  have hU := torus_eq_of_perm hb
  have hv' : IsWhitneyDisk (torus a') (torus b') x y v := by rw [hT, hU]; exact hv
  exact ⟨v, hv', whitneyClass_mk_eq hT.symm hU.symm hv hu hv' hu' hvu,
    hasMaslovIndex_of_perm ha hb hμ⟩

omit [RiemannSurface S] [Nonempty S] in
/-- The multiplicities of the class of a disc. -/
theorem isClassMultiplicity_of_perm (hu : IsWhitneyDisk (torus a) (torus b) x y u)
    (hu' : IsWhitneyDisk (torus a') (torus b') x y u) {p : S} {n : ℤ}
    (h : IsClassMultiplicity a b p (Quot.mk _ ⟨u, hu⟩) n) :
    IsClassMultiplicity a' b' p (Quot.mk _ ⟨u, hu'⟩) n := by
  obtain ⟨v, hv, hvu, hμ⟩ := h
  have hT := torus_eq_of_perm ha
  have hU := torus_eq_of_perm hb
  have hv' : IsWhitneyDisk (torus a') (torus b') x y v := by rw [hT, hU]; exact hv
  exact ⟨v, hv', whitneyClass_mk_eq hT.symm hU.symm hv hu hv' hu' hvu, hμ⟩

omit ha hb in
/-- Regularity of the free discs of index at most one. -/
theorem isRegularDisc_of_perm (hb : ∀ k, b' k = b (ρ k)) {l : ℕ} {w : Fin l → S}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hJ : haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
      ∀ (x y : ↥(torus a ∩ torus b)) (ψ : WhitneyClass (torus a) (torus b) x.1 y.1) (μ : ℤ),
        μ ≤ 1 → IsWFree a b w ψ → IsMaslovIndex a b ψ μ →
        ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b) x.1 y.1 ψ,
          (∃ z z', u z ≠ u z') → TR.IsRegularDisc 4 J (torus a) (torus b) x.1 y.1 u) :
    haveI : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
    ∀ (x y : ↥(torus a ∩ torus b')) (ψ : WhitneyClass (torus a) (torus b') x.1 y.1) (μ : ℤ),
      μ ≤ 1 → IsWFree a b' w ψ → IsMaslovIndex a b' ψ μ →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin d → ℂ) J (torus a) (torus b') x.1 y.1 ψ,
        (∃ z z', u z ≠ u z') → TR.IsRegularDisc 4 J (torus a) (torus b') x.1 y.1 u := by
  intro x y ψ μ hμ1 hfree hμ u hu hnc
  have hb' : ∀ k, b k = b' (ρ.symm k) := fun k => by rw [hb, ρ.apply_symm_apply]
  have ha : ∀ k, a k = a (Equiv.refl _ k) := fun k => rfl
  have hU : torus b' = torus b := torus_eq_of_perm hb
  obtain ⟨hac, hd, rfl, hhol⟩ := hu
  have hd0 : IsWhitneyDisk (torus a) (torus b) x.1 y.1 u := hU ▸ hd
  have h0 := hJ ⟨x.1, x.2.1, hU.subset x.2.2⟩ ⟨y.1, y.2.1, hU.subset y.2.2⟩
    (Quot.mk _ ⟨u, hd0⟩) μ hμ1 (fun m n => ⟨fun hn => (hfree m n).1
        (isClassMultiplicity_of_perm ha hb hd0 hd hn),
      fun hn => isClassMultiplicity_of_perm ha hb' hd hd0 ((hfree m n).2 hn)⟩)
    (isMaslovIndex_of_perm ha hb' hd hd0 hμ) u ⟨hac, hd0, rfl, hhol⟩ hnc
  convert h0 using 1

end FloerTheory.BorderedUniqueness

end
