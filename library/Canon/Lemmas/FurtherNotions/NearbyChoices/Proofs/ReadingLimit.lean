/-
Paths over nearby complex structures converge when they do so off the tuples with a repeated point.
-/
import Canon.Lemmas.FurtherNotions.NearbyChoices.Dependence
import Canon.Lemmas.FurtherNotions.NearbyChoices.Proofs.Reading
import Canon.Lemmas.FurtherNotions.NearbyChoices.RelativeCurve
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.Transition

/-!
# Convergence of choices

Let the complex structures of choices for one embedded diagram lie on a smooth curve.  Their paths,
carried to one surface, converge if and only if their fields converge on the surface and on the
tuples of distinct points: near the other tuples the paths are the complex structures.

## Main results

* `FurtherNotions.tendsto_pullbackPath`: the paths converge.
* `FurtherNotions.tendsto_pair`: the fields converge.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.SymFamily FurtherTheory.FloerNaturality
  FurtherProofs.FloerNaturality

noncomputable section

namespace FurtherNotions

variable {X : BasedThreeManifold} {D : AnalyticDiagram X.orientation}
  {hd : 0 < D.genus + 1 - 1} {Z : ℝ → MarkedSurface D.Surface} (T : NearbyProducts D hd Z)

/-- Off the support the pair of a choice over a nearby surface is the path, pulled back. -/
theorem Reads.mfderiv_eq_pullbackPath {a : ℝ} {K : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time a)).Carrier (D.genus + 1 - 1))} {p : StructurePair D}
    (h : Reads p (Z (T.time a)) K) {y : distinctTuples D} (hy : tupleMap (Z 0) y ∉ T.support)
    (r : ℝ) (v : Fin (D.genus + 1 - 1) → ℂ) :
    (show Fin (D.genus + 1 - 1) → ℂ from mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (tupleMap (Z 0)) y (p.2 r y v)) =
    pullbackPath (T.map a) K r (tupleMap (Z 0) y) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (tupleMap (Z 0)) y v) := by
  have hcont : Continuous (SymmetricProductSpace.map (Z 0).map : D.SymProduct → _) :=
    (symmetricMap (Z 0).map).continuous
  have hev : T.map a ∘ tupleMap (Z 0) =ᶠ[𝓝 y] tupleMap (Z (T.time a)) := by
    filter_upwards [((hcont.comp continuous_subtype_val).continuousAt).preimage_mem_nhds
      (T.isTrivialisedFamily.isClosed_support.isOpen_compl.mem_nhds hy)] with y' hy'
    exact (T.map_map_of_notMem a hy').symm
  have hc : ∀ w : Fin (D.genus + 1 - 1) → ℂ, (show Fin (D.genus + 1 - 1) → ℂ from
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (T.map a)
        (tupleMap (Z 0) y) (mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
          𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) (tupleMap (Z 0)) y w)) =
      mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
        (tupleMap (Z (T.time a))) y w := fun w => by
    have h := mfderiv_comp y ((T.map a).mdifferentiable (by simp) (tupleMap (Z 0) y))
      ((isLocalDiffeomorph_tupleMap (Z 0) y).mdifferentiableAt (by simp))
    rw [hev.mfderiv_eq] at h
    exact (DFunLike.congr_fun h w).symm
  have key : ∀ y' y'', y' = y'' → ∀ w : Fin (D.genus + 1 - 1) → ℂ,
      (show Fin (D.genus + 1 - 1) → ℂ from K r y' w) = K r y'' w := by
    rintro y' _ rfl w
    rfl
  refine mfderiv_injective (T.map a) _ ?_
  refine (hc _).trans ((h.2 r y v).trans ?_)
  refine Eq.trans ?_ (intertwines_pullbackPath (T.map a) K r _ _).symm
  exact (key _ _ hev.self_of_nhds.symm _).trans (congrArg (K r _) (hc v).symm)

/-- **Convergence of choices.**  The paths of choices over the surfaces of a smooth curve, carried
to the surface at the time zero, converge when the pairs that read them do. -/
theorem tendsto_pullbackPath {ι : Type*} {l : Filter ι} {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    {K : ∀ i, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time (a i))).Carrier (D.genus + 1 - 1))}
    (hK : ∀ i, (recordData D hd (Z (T.time (a i)))).IsPath (K i))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀) {p : ι → StructurePair D} {p₀ : StructurePair D}
    (hp : Tendsto p l (𝓝 p₀)) (hpK : ∀ i, Reads (p i) (Z (T.time (a i))) (K i))
    (hp₀ : Reads p₀ (Z 0) J₀) :
    Tendsto (fun i => pullbackPath (T.map (a i)) (K i)) l (𝓝 J₀) := by
  have hac : ∀ i, IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (pullbackPath (T.map (a i)) (K i)) := fun i =>
    (isAlmostComplexPath_iff (intertwines_pullbackPath (T.map (a i)) _)).1 (hK i).1
  refine tendsto_of_forall_tendstoOver (fun i => contDiffOn_coefficients (hac i).2)
    (contDiffOn_coefficients hJ₀.1.2) fun x => ?_
  have hV := (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal
  by_cases hx : x ∈ (recordData D hd (Z 0)).nearDiagonal
  · have hid : ∀ (x : SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))
        (v : Fin (D.genus + 1 - 1) → ℂ), (show Fin (D.genus + 1 - 1) → ℂ from
          mfderiv 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) id x v) = v :=
      fun x v => by rw [mfderiv_id]; rfl
    have hlim : Tendsto (fun i => referencePath T.map (a i)) l (𝓝 (complexStructurePath _)) :=
      T.referencePath_zero ▸ tendsto_referencePath T.isTrivialisedFamily ha
    refine ⟨_, hV.mem_nhds hx, tendstoOver_of_intertwines (Φ := id) hV
      (fun x _ => (Diffeomorph.refl _ _ _).isLocalDiffeomorph x) (fun i r hr x hx v => ?_)
      (fun r hr x hx v => ?_) (fun i => contDiffOn_coefficients
        (isAlmostComplexPath_referencePath T.map (a i)).2)
      (contDiffOn_coefficients ComplexStructurePath.isAlmostComplexPath_smul_I.2) hlim⟩
    · refine (hid _ _).trans ((congrArg (fun L : _ →L[ℝ] Fin (D.genus + 1 - 1) → ℂ => L v)
        (T.pullbackPath_of_mem (hK i) hr hx)).trans ?_)
      exact congrArg (referencePath T.map (a i) r x) (hid x v).symm
    · refine (hid _ _).trans ((hJ₀.2.1 r hr x hx v).trans ?_)
      exact congrArg (complexStructurePath _ r x) (hid x v).symm
  · have hx₁ : x ∉ T.support := fun h => hx (T.support_subset h)
    have hcont : Continuous (SymmetricProductSpace.map (Z 0).map : D.SymProduct → _) :=
      (symmetricMap (Z 0).map).continuous
    obtain ⟨z, rfl⟩ := (symmetricHomeomorph (d := D.genus + 1 - 1) (Z 0).map).surjective x
    have hz : z ∈ distinctTuples D := by
      rw [← SetLike.mem_coe, coe_distinctTuples]
      rintro ⟨q, hq, rfl⟩
      exact hx ((recordData D hd (Z 0)).toNearlySymmetricData.diagonal_subset
        ⟨(Z 0).map ∘ q, fun h => hq h.of_comp, (SymmetricProductSpace.map_mk _ q).symm⟩)
    refine exists_tendstoOver (Ψ := tupleMap (Z 0)) (x := ⟨z, hz⟩)
      (A := tupleMap (Z 0) ⁻¹' T.supportᶜ) ?_ (isLocalDiffeomorph_tupleMap (Z 0) ⟨z, hz⟩)
      (J' := fun i => (p i).2) (J'₀ := p₀.2) (fun i r hr y hy v => ?_)
      (fun r hr y hy v => hp₀.2 r y v) (fun i => (hpK i).contDiffOn (hK i).1)
      (hp₀.contDiffOn hJ₀.1) ((continuous_snd.tendsto p₀).comp hp)
    · exact ((hcont.comp continuous_subtype_val).continuousAt).preimage_mem_nhds
        (T.isTrivialisedFamily.isClosed_support.isOpen_compl.mem_nhds hx₁)
    · exact (hpK i).mfderiv_eq_pullbackPath T hy r v

/-- **Convergence of the pairs.**  The pairs that read choices over the surfaces of a smooth curve
converge when the paths of the choices, carried to the surface at the time zero, do. -/
theorem tendsto_pair (hZ : IsSurfaceFamily univ fun t => (Z t).map) {ι : Type*} {l : Filter ι}
    {a : ι → ℝ} (ha : Tendsto a l (𝓝 0))
    {K : ∀ i, EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z (T.time (a i))).Carrier (D.genus + 1 - 1))}
    (hK : ∀ i, (recordData D hd (Z (T.time (a i)))).IsPath (K i))
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ)
      (SymmetricProductSpace (Z 0).Carrier (D.genus + 1 - 1))}
    (hJ₀ : (recordData D hd (Z 0)).IsPath J₀)
    (hlim : Tendsto (fun i => pullbackPath (T.map (a i)) (K i)) l (𝓝 J₀))
    {p : ι → StructurePair D} {p₀ : StructurePair D}
    (hpK : ∀ i, Reads (p i) (Z (T.time (a i))) (K i)) (hp₀ : Reads p₀ (Z 0) J₀) :
    Tendsto p l (𝓝 p₀) := by
  have hb : Tendsto (fun i => T.time (a i)) l (𝓝 0) := T.tendsto_time.comp ha
  have hcont : Continuous (tupleMap (D := D) (Z 0)) :=
    (symmetricMap (Z 0).map).continuous.comp continuous_subtype_val
  refine Tendsto.prodMk_nhds (tendsto_field_iff.2 <| tendsto_of_forall_tendstoOver
    (fun i => (hpK i).1.contDiffOn_coefficients) hp₀.1.contDiffOn_coefficients fun x =>
      ⟨univ, univ_mem, tendstoOver_of_dependsSmoothly isOpen_univ hZ.dependsSmoothly
        (fun t x _ => (Z t).map.mdifferentiable (by simp) x)
        (fun t x _ => ((Z t).map.mfderivToContinuousLinearEquiv (by simp) x).injective) hb
        (fun i r _ x _ v => (hpK i).1 x v) fun r _ x _ v => hp₀.1 x v⟩)
    (tendsto_of_forall_tendstoOver (fun i => (hpK i).contDiffOn (hK i).1) (hp₀.contDiffOn hJ₀.1)
      fun x => ?_)
  by_cases hx : tupleMap (Z 0) x ∈ (recordData D hd (Z 0)).nearDiagonal
  · have hV : IsOpen (tupleMap (D := D) (Z 0) ⁻¹' (recordData D hd (Z 0)).nearDiagonal) :=
      (recordData D hd (Z 0)).toNearlySymmetricData.isOpen_nearDiagonal.preimage hcont
    refine ⟨_, hV.mem_nhds hx, tendstoOver_of_dependsSmoothly hV
      (F := fun t => tupleMap (Z t)) ((hZ.dependsSmoothly_map (D.genus + 1 - 1)).comp
        (m := (Subtype.val : distinctTuples D → D.SymProduct))
        (fun x _ => (coe_distinctTuples D).le x.2)
        (fun x _ => Manifold.isLocalDiffeomorph_subtype_val (distinctTuples D) x)
        fun t _ x hx => (isLocalDiffeomorphAt_map (Z t).map hx).mdifferentiableAt (by simp))
      (fun t x _ => (isLocalDiffeomorph_tupleMap (Z t) x).mdifferentiableAt (by simp))
      (fun t x _ => ((isLocalDiffeomorph_tupleMap (Z t) x).mfderivToContinuousLinearEquiv
        (by simp)).injective) hb (fun i r hr x hx v => ?_) fun r hr x hx v => ?_⟩
    · exact ((hpK i).2 r x v).trans ((hK i).2.1 r hr _ (NearbyProducts.map_mem_nearDiagonal hx) _)
    · exact (hp₀.2 r x v).trans (hJ₀.2.1 r hr _ hx _)
  · have hW : IsOpen (tupleMap (D := D) (Z 0) ⁻¹' T.supportᶜ) :=
      T.isTrivialisedFamily.isClosed_support.isOpen_compl.preimage hcont
    exact ⟨_, hW.mem_nhds fun h => hx (T.support_subset h), tendstoOver_of_intertwines hW
      (fun x _ => isLocalDiffeomorph_tupleMap (Z 0) x)
      (fun i r _ x hx v => (hpK i).mfderiv_eq_pullbackPath T hx r v) (fun r _ x _ v => hp₀.2 r x v)
      (fun i => contDiffOn_coefficients ((isAlmostComplexPath_iff
        (intertwines_pullbackPath (T.map (a i)) _)).1 (hK i).1).2)
      (contDiffOn_coefficients hJ₀.1.2) hlim⟩

end FurtherNotions
