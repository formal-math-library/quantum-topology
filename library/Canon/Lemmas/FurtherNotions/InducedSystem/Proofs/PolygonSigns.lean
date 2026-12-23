/-
Signed counts of a balanced diagram over a nice picture as sums of signs of polygons.
-/
import Canon.Lemmas.FloerApplications.Based.Sutured.NotTaut.Proofs.TailOrbit
import Canon.Lemmas.FloerApplications.Based.Sutured.Proofs.CappedWeights
import Canon.Lemmas.FloerTheory.SuturedDecomposition.Count.Proofs.CountedSums
import Canon.Lemmas.FloerTheory.SuturedFamily.Proofs.GroupTransfer
import Canon.Lemmas.FurtherNotions.InducedSystem.Proofs.PolygonDiscs

/-!
# Signs of polygons over a nice picture

Let an admissible balanced diagram lie over a nice picture.  Near the complex structure every
coherent system of orientations counts between two generators over the outside of the region the
sum of signs of the domains of index one, and each of these is the sign of the disks with this
domain at the complex structure.

## Main results

* `FurtherNotions.InducedSystem.exists_polygonSigns`: the signs.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.Cells Sutured
  SymmetricProductSpace
open _root_.Sutured.BalancedDiagram _root_.Sutured.BalancedDiagram.NicePicture
open FarFloer FarFloer.Sutured
open FarFloer.Based (AnalyticData Systems cappedDiagram IsHatClass BasedDiagram)

noncomputable section

namespace FurtherNotions.InducedSystem

/-- An orbit whose sign is not zero has it. -/
theorem hasDiskSign_of_diskSign_ne_zero {d : ℕ} {X : Type*} [TopologicalSpace X]
    [ChartedSpace (Fin d → ℂ) X] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X]
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)} {Tα Tβ : Set X}
    {o : CoherentOrientation 𝒥 Tα Tβ} {x y : ↥(Tα ∩ Tβ)} {φ : WhitneyClass Tα Tβ (x : X) y}
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {O : Set C(closedBall (0 : ℂ) 1, X)}
    (h : o.diskSign J φ O ≠ 0) : o.HasDiskSign J φ O (o.diskSign J φ O) := by
  unfold CoherentOrientation.diskSign at h ⊢
  split_ifs at h ⊢ with h₁ h₂
  exacts [h₁, h₂, absurd rfl h]

/-- The weighted count of orbits when only the classes of an injective family have some. -/
theorem orbitCount_eq_finsum {B : BasedDiagram}
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))}
    (o : CoherentOrientation 𝒥 (Based.TR.lowerTorus B) (Based.TR.upperTorus B))
    (r : ∀ x y : B.Generator, WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) (y : SymmetricProductSpace B.Surface B.d) → ℤˣ)
    (J : EndomorphismPath 𝓘(ℝ, Fin B.d → ℂ) (SymmetricProductSpace B.Surface B.d))
    {x y : B.Generator} [Finite (Signs.HatOrbit J x y)] {ι : Type*} [Finite ι]
    (ψ : ι → WhitneyClass (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
      (x : SymmetricProductSpace B.Surface B.d) (y : SymmetricProductSpace B.Surface B.d))
    (hinj : Injective ψ) (hψ : ∀ i, Signs.Avoids 1 (ψ i))
    (honly : ∀ φ, Signs.Avoids (x := x) (y := y) 1 φ →
      (unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower)) (torus (range ∘ B.upper))
        x.1 y.1 φ).Nonempty → φ ∈ range ψ) :
    Signs.orbitCount o r J x y = ∑ᶠ i, (r x y (ψ i) : ℤ) *
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
        (torus (range ∘ B.upper)) x.1 y.1 (ψ i), o.diskSign (x := x) (y := y) J (ψ i) O := by
  classical
  set U := fun φ => unparametrizedModuli 𝓘(ℝ, Fin B.d → ℂ) J (torus (range ∘ B.lower))
    (torus (range ∘ B.upper)) x.1 y.1 φ
  let e : (Σ i, ↥(U (ψ i))) → Signs.HatOrbit J x y := fun t => ⟨⟨ψ t.1, hψ t.1⟩, t.2⟩
  have he : Bijective e := by
    refine ⟨fun ⟨i, O⟩ ⟨j, Q⟩ h => ?_, fun ⟨⟨φ, hφ⟩, O⟩ => ?_⟩
    · obtain rfl := hinj (congrArg (fun t => t.1.1) h)
      simpa [e] using h
    · obtain ⟨i, rfl⟩ := honly φ hφ ⟨O.1, O.2⟩
      exact ⟨⟨i, O⟩, rfl⟩
  have : Finite (Σ i, ↥(U (ψ i))) := Finite.of_injective e he.1
  have := fun i => Finite.of_injective (fun O : ↥(U (ψ i)) => (⟨i, O⟩ : Σ i, ↥(U (ψ i))))
    fun _ _ h => by simpa using h
  have := Fintype.ofFinite ι
  have := fun i => Fintype.ofFinite ↥(U (ψ i))
  rw [Signs.orbitCount, ← finsum_eq_of_bijective e he fun t => rfl, finsum_eq_sum_of_fintype,
    Fintype.sum_sigma, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.mul_sum]

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {D : BalancedDiagram γ} {C₀ : SurfaceCut D.Surface}
  {N : NicePicture D C₀} {M' : Type} [TopologicalSpace M']
  [ChartedSpace (EuclideanHalfSpace 3) M'] [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M']
  {o' : Manifold.Orientation (𝓡∂ 3) M'} {γ' : SuturedManifold o'} {E : BalancedDiagram γ'}
  [Nonempty E.Surface] {L : N.LiftedPair E.Surface}
  {hd : E.size = D.size} (hl : ∀ k, range (E.lower k) = L.pair.circles false (Fin.cast hd k))
  (hu : ∀ k, range (E.upper k) = L.pair.circles true (Fin.cast hd k))
  (hedge : ∀ b, C₀.freeEdge b ⊆ frontier C₀.region)
  (hsep : (∀ z ∈ (L.sheet false).source ∩ (L.sheet true).source, ∀ p ∈ interior C₀.region,
    L.proj z ≠ N.inclusion p) ∨ Function.Injective L.proj)
  (hfree : ∀ b i t, N.coarse.curve b i t ∉ N.inclusion '' C₀.freeEdge b)

include hl hu hedge hsep hfree in
/-- **The signs of polygons.**  Near the complex structure a coherent system counts the signs of
the domains of index one, which are those of their disks. -/
theorem exists_polygonSigns (hE : E.IsAdmissible) (h : 0 < E.size)
    {T : SurfaceFloerData (range ∘ E.lower) (range ∘ E.upper)} (or : T.Orientations) :
    ∃ P : T.Path → Prop, T.HoldsForGenericPath P ∧
      ∀ (x y : E.Generator) (x₀ y₀ : SymmetricProductSpace E.Surface D.size),
        points x₀ = points x.1 → points y₀ = points y.1 →
        (∀ p, p ∈ points x₀ ∨ p ∈ points y₀ → L.proj p ∉ closure (N.inclusion '' C₀.region)) →
      ∃ σ : (E.Surface → ℤ) → ℤ,
        (∀ᶠ (Q : EndomorphismPath 𝓘(ℝ, Fin E.size → ℂ) E.SymProduct) in
          𝓝[{Q | IsNearlySymmetricPathFor SymmetricProductSpace.mk T.nearDiagonal T.metric Q}]
            complexStructurePath (d := E.size) E.SymProduct,
          ∀ J : T.Path, EqOn J.1 Q (Icc 0 1) → P J →
            or.signedCount J.1 x y (E.IsCounted x y) = ∑ᶠ f ∈ L.indexOneDomains x₀ y₀, σ f) ∧
        ∀ f ∈ L.indexOneDomains x₀ y₀,
          ∀ (φ : WhitneyClass (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1)
            (u : C(closedBall (0 : ℂ) 1, E.SymProduct)),
            IsDomain (range ∘ E.lower) (range ∘ E.upper) φ f →
            u ∈ moduliSpace 𝓘(ℝ, Fin E.size → ℂ) (complexStructurePath (d := E.size) _)
              (torus (range ∘ E.lower)) (torus (range ∘ E.upper)) x.1 y.1 φ →
            or.HasDiskSign (x := x) (y := y) (complexStructurePath (d := E.size) _) φ
              {v | IsTranslate u v} (σ f) := by
  classical
  obtain ⟨õ, -, hõ⟩ := Signs.exists_tamed_extension h or
  obtain ⟨K, C, hK, hV, hKout, hreal⟩ := exists_large_capping T
  obtain ⟨o', r, -, hread⟩ := Based.hasTamedWeights γ' E C h hE hK õ
  have hw := hread T or hV hKout hõ
  obtain ⟨A, hAp, -, hgen⟩ := Based.exists_cappedData C hK hV h
  have htame : {J | A.IsPath J} ⊆ {J | Orientation.IsTamedPath (Based.TR.lowerTorus
      (cappedDiagram C h)) (Based.TR.upperTorus (cappedDiagram C h)) J} := fun _ hJ =>
    Signs.isTamedPath_based A.toNearlySymmetricData hJ
  set os : Systems A := Signs.restrictPaths o' htame
  have hos : ∀ J, A.IsPath J → ∀ {a b : (cappedDiagram C h).Generator}
      (χ : WhitneyClass (torus (range ∘ C.lower)) (torus (range ∘ C.upper)) a.1 b.1) O,
      os.diskSign (x := a) (y := b) J χ O = o'.diskSign (x := a) (y := b) J χ O :=
    fun J hJ a b χ O => Signs.diskSign_eq_of_sign_eq (o := o') (o' := os) (htame hJ) hJ
      (fun _ _ _ _ => rfl) O
  refine ⟨fun J => ∀ x y, Finite (Signs.HatOrbit (D := cappedDiagram C h) (C.pushPath J.1) x y),
    hgen _ _ (holdsForGenericPath_isPath_finite A (Based.isAdmissible_cappedDiagram C h hE))
      fun J J' heq hJ' x y =>
        have := hJ'.2 x y
        Finite.of_equiv _ (Equiv.sigmaCongrRight fun t : {φ // Signs.Avoids
          (D := cappedDiagram C h) (x := x) (y := y) 1 φ} => Equiv.setCongr
            (Based.unparametrizedModuli_congr heq _ _ _ _ t.1)), fun x y x₀ y₀ hpx hpy hout => ?_⟩
  have hx := mem_tori_of_points_eq hl hu hpx
  have hy := mem_tori_of_points_eq hl hu hpy
  have hfin : (L.indexOneDomains x₀ y₀).Finite :=
    ((L.bijOn_indexOneDomains hx hy hout hedge hsep hfree).finite_iff_finite).2
      (finite_indexOneDomains ⟨L.map_mem_torus hx.1, L.map_mem_torus hx.2⟩
        ⟨L.map_mem_torus hy.1, L.map_mem_torus hy.2⟩)
  have : Finite ↥(L.indexOneDomains x₀ y₀) := hfin
  have hpoly := fun f (hf : f ∈ L.indexOneDomains x₀ y₀) =>
    isPolygonDomain_extend_of_mem C hl hu hpx hpy hK hreal hout hedge hsep hfree h hf
  have hclass := fun f (hf : f ∈ L.indexOneDomains x₀ y₀) =>
    exists_isHatClass_extend C hl hu hpx hpy hK h hreal hout hf
  choose ψ hψ hψhat hev using fun f : ↥(L.indexOneDomains x₀ y₀) =>
    eventually_classSum_eq_polygonSign A (hclass f.1 f.2).choose_spec.2
      (hclass f.1 f.2).choose_spec.1
      (hasNoFlatDomainsBelow_cappedDiagram C hl hu hKout hK h hE _) (hpoly f.1 f.2)
  refine ⟨fun f => if hf : f ∈ L.indexOneDomains x₀ y₀ then
    (r (C.generatorEquiv x) (C.generatorEquiv y) (ψ ⟨f, hf⟩) : ℤ) *
      polygonSign A os (C.generatorEquiv x) (C.generatorEquiv y) (C.extend f) else 0, ?_, ?_⟩
  · filter_upwards [Based.eventually_pushPath C hK hV h A hAp (eventually_all.2 hev)]
      with Q hQ J hJQ hJfin
    have heq : EqOn (C.pushPath J.1) (C.pushPath Q) (Icc 0 1) := fun s hs => funext fun z => by
      show Stab.pushPath _ _ J.1 s z = Stab.pushPath _ _ Q s z
      unfold Stab.pushPath
      rw [hJQ hs]
    have hinj : Injective ψ := fun f g hfg => Subtype.ext <|
      eq_of_extend_eq C hl hu hpx hpy hreal f.2 g.2 ((hψ f).eqOn (hfg ▸ hψ g))
    obtain ⟨G, ⟨-, -, hVA, -, hBV, -⟩, -⟩ := A.exists_isNearlySymmetric
    have := hJfin (C.generatorEquiv x) (C.generatorEquiv y)
    rw [Signs.signedCount_eq_orbitCount C h or o' r hK hV hKout hw J hJfin,
      orbitCount_eq_finsum o' r _ ψ hinj ?_ ?_, ← finsum_set_coe_eq_finsum_mem]
    · refine finsum_congr fun f => ?_
      rw [dif_pos f.2, Based.unparametrizedModuli_congr heq, ← (hQ f).2 os]
      refine congrArg _ (finsum_mem_congr rfl fun O _ => ?_)
      rw [← hos _ (hAp J)]
      exact Signs.diskSign_congr_path os heq.symm (IsNearlySymmetricPathFor.congr (hAp J) heq.symm)
        (hAp J) O
    · exact fun f => ⟨(hψhat f).2, ((hψhat f).1 1).2 rfl⟩
    · rintro φ ⟨hφw, hφμ⟩ ⟨O, hO⟩
      obtain ⟨u, hum, -⟩ := id hO
      obtain ⟨F, hF, hpos⟩ := exists_nonneg_isDomain
        (fun i => ((cappedDiagram C h).isClosed_circles i).1)
        (fun i => ((cappedDiagram C h).isClosed_circles i).2) A.meetsEveryRegion hVA hBV
        (hAp J).2.1 hum
      have hF0 : ∀ m, F ((cappedDiagram C h).w m) = 0 := fun m =>
        ((hF _ ((cappedDiagram C h).w_notMem m) 0).1 ((hφw m 0).2 rfl)).symm
      obtain ⟨f, hf, hFf⟩ := exists_mem_indexOneDomains_of_isHatClass C hl hu hpx hpy hKout hK h
        hout hedge hsep hfree (Based.isHatClass_of_isDomain hF hφμ hF0 hF) hF hpos
      refine ⟨⟨f, hf⟩, by_contra fun hne => ?_⟩
      rw [Based.unparametrizedModuli_congr heq] at hO
      exact ((hQ ⟨f, hf⟩).1 φ (hF.congr hFf) (Ne.symm hne)).subset hO
  · intro f hf φ u hφf hum
    obtain ⟨φ₁, -, hφ₁, hφ₁f, -⟩ :=
      exists_disc_of_mem_indexOneDomains hl hu hpx hpy hout hedge hsep hfree h hf
    have hφ := isCounted_of_isDomain h hφ₁ hφ₁f hφf
    show or.HasDiskSign _ _ _ (dite _ _ _)
    rw [dif_pos hf]
    obtain ⟨-, -, χ, -, hv, hdom⟩ := exists_hatClass_push C hK hV hKout h hφ hum
    obtain ⟨G, hG⟩ := exists_isDomain χ
    have hχ := hG.congr (hdom f G hφf hG)
    obtain rfl : χ = ψ ⟨f, hf⟩ := by_contra fun hne =>
      (((hev ⟨f, hf⟩).self_of_nhdsWithin A.isPath_complexStructurePath).1 χ hχ hne).subset
        ⟨_, hv, rfl⟩
    obtain ⟨hs, hunit⟩ := polygonSign_eq A os (hclass f hf).choose_spec.2
      (((hclass f hf).choose_spec.1.1 1).2 rfl) (hpoly f hf) hχ hv
    have hsign := hw ⟨_, complexStructurePath_mem_paths T⟩ x y φ hφ u hum (ψ ⟨f, hf⟩)
      (by rw [pushPath_complexStructurePath]; exact hv)
    rw [pushPath_complexStructurePath, ← hos _ A.isPath_complexStructurePath, ← hs] at hsign
    rw [← hsign]
    exact hasDiskSign_of_diskSign_ne_zero (hsign ▸ mul_ne_zero (Units.ne_zero _) hunit.ne_zero)

end FurtherNotions.InducedSystem

end
