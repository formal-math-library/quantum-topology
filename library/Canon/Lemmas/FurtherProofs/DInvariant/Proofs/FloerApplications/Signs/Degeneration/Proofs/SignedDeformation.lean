import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedOrientations
import Canon.Lemmas.FloerApplications.Signs.Degeneration.Proofs.SignedZero
import Canon.Lemmas.FloerApplications.Signs.Transport.TamedNearby
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.PushedSigns
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedPath
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Degeneration.Proofs.SignedPersistence
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerApplications.Signs.Marked.Proofs.SameData

/-!
# The signed count along a deformation

At parameters near a given one some regular path has, for some system of orientations on all tamed
paths, the signed count of pairs that cover the surface once of a path and a system given there:
the identification of the symmetric products carries the system, and the products of the signed
counts of the classes persist.  The count depends neither on data, path nor system, so it is locally
constant in the parameter, hence constant.

## Main results

* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.eventually_exists_signedFull_eq`: nearby
  parameters.
* `FurtherProofs.DInvariant.FarFloer.Signs.Degeneration.signedFull_eq_at`: any two parameters.
-/

open scoped Manifold ContDiff Topology ENNReal

open Set Function Filter HeegaardFloer HeegaardFloer.PathCoefficients HeegaardFloer.ModuliTransport
  FloerAnalysis FloerAnalysis.SymFamily

open FloerAnalysis.Orientation (IsTamedPath)

open FloerAnalysis.Degeneration (Gen Cls Orbits IsFull FullPairs)

noncomputable section

namespace FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

open _root_.FarFloer.Signs _root_.FarFloer.Signs.Degeneration

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {D₀ : PointedDiagram} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace ℂ S'] [RiemannSurface S'] (F : Beltrami.Deformation D₀.Surface S')
  (A₀ : AnalyticData D₀) (hk : D₀.k = 1)

include hk in
/-- **Near a parameter** some regular path and some system have the signed count of given ones
there. -/
theorem eventually_exists_signedFull_eq {t₀ : ℝ}
    {J₀ : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t₀) D₀.d)}
    (hJ₀ : (F.dataAt A₀ t₀).IsPath J₀) (hreg : (F.diagramAt t₀).IsMinusRegular 3 J₀)
    (õ : CoherentOrientation
      {J | IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) J}
      (torus (range ∘ (F.diagramAt t₀).lower)) (torus (range ∘ (F.diagramAt t₀).upper))) :
    ∀ᶠ t in 𝓝 t₀, ∃ (K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
        (SymmetricProductSpace (F.At t) D₀.d))
      (o : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ (F.diagramAt t).lower))
          (torus (range ∘ (F.diagramAt t).upper)) J}
        (torus (range ∘ (F.diagramAt t).lower)) (torus (range ∘ (F.diagramAt t).upper))),
      (F.dataAt A₀ t).IsPath K ∧ (F.diagramAt t).IsMinusRegular 3 K ∧
      ∀ x : D₀.Generator,
        signedFull (F.diagramAt t).lower (F.diagramAt t).upper o K (F.generatorAt t x) =
          signedFull (F.diagramAt t₀).lower (F.diagramAt t₀).upper õ J₀ (F.generatorAt t₀ x) := by
  classical
  have hp : (2 : ℝ≥0∞) < 3 := by norm_num
  have hp' : (3 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  obtain ⟨ε, τ, W, Φ, hε, -, hτ, hW, hWV, hid, hcont, hbase, hmk, h₀, hsm⟩ :=
    F.exists_product_family (d := D₀.d) t₀ (F.dataAt A₀ t₀).isOpen_nearDiagonal
      (F.dataAt A₀ t₀).diagonal_subset
  have hτ₀ : τ t₀ = t₀ := hτ t₀ (Metric.mem_ball_self hε)
  have hF := F.isTrivialisedFamily A₀ Φ hW hτ₀ hid hbase hmk hsm
  obtain ⟨J', ⟨-, -, -, hdiag, -, hVT, hg⟩, -⟩ := (F.dataAt A₀ t₀).exists_isNearlySymmetric
  have himage : ∀ a, Φ a '' (F.dataAt A₀ t₀).nearDiagonal =
      (F.dataAt A₀ (τ a)).nearDiagonal := fun a => by
    rw [F.nearDiagonal_dataAt_eq A₀ t₀ (τ a)]
    exact image_eq_image_of_eqOn_compl (Φ a).bijective (Homeomorph.bijective _) hWV
      (F.eqOn_compl_support hid a)
  have htamed : ∀ᶠ a in 𝓝 t₀, ∀ K, (F.dataAt A₀ (τ a)).IsPath K →
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) (pullbackPath (Φ a) K) :=
    (eventually_isTamedPath_pullbackPath hF hWV hdiag h₀ hg hJ₀
      (F.diagramAt t₀).isCurveFamily_lower (F.diagramAt t₀).isCurveFamily_upper
      (F.diagramAt t₀).contMDiff_lower (F.diagramAt t₀).contMDiff_upper hVT).mono
      fun a ha K hK => ha K (by rw [himage a]; exact hK)
  have htame : ∀ᶠ q in F.nearbyPullbacks A₀ Φ J₀,
      IsTamedPath (torus (range ∘ (F.diagramAt t₀).lower))
        (torus (range ∘ (F.diagramAt t₀).upper)) q.2 :=
    (((F.tendsto_fst_nearbyPullbacks A₀).eventually htamed).and
      (F.eventually_exists_isPath_nearbyPullbacks A₀)).mono
        fun q ⟨hq, K, hK, hKq⟩ => hKq ▸ hq K hK
  set D := F.diagramAt t₀
  let Q : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) → Prop :=
    fun K => ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y) (ψ : Cls D.lower D.upper y x),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 →
      IsFull D.lower D.upper (juxtapose φ ψ) →
      (Orbits D.lower D.upper K φ).Finite → (Orbits D.lower D.upper K ψ).Finite →
      (∑ᶠ O ∈ Orbits D.lower D.upper K φ, õ.diskSign (x := x) (y := y) K φ O) *
          ∑ᶠ O ∈ Orbits D.lower D.upper K ψ, õ.diskSign (x := y) (y := x) K ψ O =
        (∑ᶠ O ∈ Orbits D.lower D.upper J₀ φ, õ.diskSign (x := x) (y := y) J₀ φ O) *
          ∑ᶠ O ∈ Orbits D.lower D.upper J₀ ψ, õ.diskSign (x := y) (y := x) J₀ ψ O
  have hgen := F.eventually_exists_generic_pullback A₀ hW hWV hτ₀ hid hcont hbase h₀ hsm hJ₀
    (fun t J => (F.dataAt A₀ t).IsPath J ∧ (F.diagramAt t).IsMinusRegular 3 J)
    (fun t => (F.diagramAt t).holdsForGenericPath_isMinusRegular hk (F.dataAt A₀ t)) (Q := Q)
    ((Filter.eventually_inf_principal.1
      (eventually_forall_finsum_mul_nearbyPullbacks F A₀ hWV hid hF hJ₀ hk hp hp' hreg
        htame)).mono fun q hq J hJ hJq => hq ⟨J, hJ, hJq⟩ õ)
  filter_upwards [hgen, htamed, Metric.ball_mem_nhds t₀ hε]
    with a ⟨K, hK, ⟨_, hKreg⟩, hQ, htori, hhom⟩ hta hab
  suffices hs : ∃ (K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ)
        (SymmetricProductSpace (F.At (τ a)) D₀.d))
      (o : CoherentOrientation
        {J | IsTamedPath (torus (range ∘ (F.diagramAt (τ a)).lower))
          (torus (range ∘ (F.diagramAt (τ a)).upper)) J}
        (torus (range ∘ (F.diagramAt (τ a)).lower)) (torus (range ∘ (F.diagramAt (τ a)).upper))),
      (F.dataAt A₀ (τ a)).IsPath K ∧ (F.diagramAt (τ a)).IsMinusRegular 3 K ∧
      ∀ x : D₀.Generator,
        signedFull (F.diagramAt (τ a)).lower (F.diagramAt (τ a)).upper o K
            (F.generatorAt (τ a) x) =
          signedFull D.lower D.upper õ J₀ (F.generatorAt t₀ x) by
    rwa [hτ a hab] at hs
  set hm := F.identify t₀ (τ a)
  have hh := F.isOrientationPreservingOn_identify t₀ (τ a)
  have hl := fun s hs => htori s (Or.inl hs)
  have hu := fun s hs => htori s (Or.inr hs)
  obtain ⟨o₁, ho₁⟩ := exists_pushed_orientation (D := D) (h := hm) (hh := hh) hl hu hhom õ
    (𝒥 := {J | (F.dataAt A₀ (τ a)).IsPath J}) (fun _ hJ => hJ.1) hta
  obtain ⟨o, ho⟩ := exists_tamed_extension_pointed (D := F.diagramAt (τ a)) o₁
  refine ⟨K, o, hK, hKreg, fun x => ?_⟩
  obtain ⟨G, ⟨hmfin, -, -, -, -, -, -⟩, -⟩ := (F.dataAt A₀ (τ a)).exists_isNearlySymmetric
  obtain ⟨l, w, -, hw⟩ := hmfin.fin_param
  have hS := (F.dataAt A₀ (τ a)).squareInputs hp hp' hK hKreg hk hw
  set x₀ := F.generatorAt t₀ x
  have := finite_fullPairs (D := F.diagramAt t₀) hk (F.dataAt A₀ t₀) hp hp' hJ₀ hreg x₀
  have : Finite (FullPairs (F.diagramAt (τ a)).lower (F.diagramAt (τ a)).upper K
      (D.pushGenerator hm hh x₀)) :=
    finite_fullPairs (D := F.diagramAt (τ a)) hk (F.dataAt A₀ (τ a)) hp hp' hK hKreg _
  have key := signedFull_eq_of_matches (J := J₀) (J' := K) õ o (D.pushGenerator hm hh)
    (fun x y => D.pushClass hm hh x.1 y.1) (h := hm) hm.surjective
    (fun p => by
      change hm p ∈ offCurves (range ∘ (D.pushforward hm hh).lower)
        (range ∘ (D.pushforward hm hh).upper) ↔ _
      rw [show range ∘ (D.pushforward hm hh).lower =
          fun k => hm.toHomeomorph '' (range ∘ D.lower) k from
          funext fun k => range_comp hm (D.lower k),
        show range ∘ (D.pushforward hm hh).upper =
          fun k => hm.toHomeomorph '' (range ∘ D.upper) k from
          funext fun k => range_comp hm (D.upper k),
        offCurves_image]
      exact hm.injective.mem_set_image)
    (fun x y φ => D.isMaslovIndex_pushClass_iff hm hh x y φ 1)
    (fun p _ x y φ n => D.isClassMultiplicity_pushClass_iff hm hh x.1 y.1 φ p n) x₀
    fun y φ ψ hφ hψ hfull => ?_
  · refine Eq.trans (congrArg _ (Subtype.ext ?_)) key
    show SymmetricProductSpace.map (F.toBase (τ a)).symm x.1 =
      SymmetricProductSpace.map hm (SymmetricProductSpace.map (F.toBase t₀).symm x.1)
    rw [SymmetricProductSpace.map_map]
    rfl
  have hsum : ∀ (x y : D.Generator) (φ : Cls D.lower D.upper x y),
      ∑ᶠ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K
          (torus (range ∘ (D.pushforward hm hh).lower))
          (torus (range ∘ (D.pushforward hm hh).upper)) (D.pushGenerator hm hh x).1
          (D.pushGenerator hm hh y).1 (D.pushClass hm hh x.1 y.1 φ),
        o.diskSign (x := D.pushGenerator hm hh x) (y := D.pushGenerator hm hh y) K
          (D.pushClass hm hh x.1 y.1 φ) O =
      ∑ᶠ O ∈ Orbits D.lower D.upper (pullbackPath (Φ a) K) φ,
        õ.diskSign (x := x) (y := y) (pullbackPath (Φ a) K) φ O := fun x y φ => by
    refine Eq.trans ?_ (ho₁ K hK x y φ)
    exact finsum_mem_congr rfl fun O _ => ho K hK _ _ _ O
  have hfinite : ∀ {x y : D.Generator} {φ : Cls D.lower D.upper x y},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      (Orbits D.lower D.upper (pullbackPath (Φ a) K) φ).Finite := fun {x y φ} hφ => by
    have hf : (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) K
        (torus (range ∘ (D.pushforward hm hh).lower))
        (torus (range ∘ (D.pushforward hm hh).upper)) (D.pushGenerator hm hh x).1
        (D.pushGenerator hm hh y).1 (D.pushClass hm hh x.1 y.1 φ)).Finite :=
      hS.finite_orbits (x := D.pushGenerator hm hh x) (y := D.pushGenerator hm hh y)
        (φ := D.pushClass hm hh x.1 y.1 φ) ((D.isMaslovIndex_pushClass_iff hm hh x y φ 1).2 hφ)
    exact finite_orbits_pullbackPath hl hu hhom hf
  exact (congrArg₂ (· * ·) (hsum x₀ y φ) (hsum y x₀ ψ)).trans
    (hQ x₀ y φ ψ hφ hψ hfull (hfinite hφ) (hfinite hψ))

include hk A₀ in
/-- **Along a deformation** the signed count is constant, for any data, regular paths and systems
on the tamed paths. -/
theorem signedFull_eq_at {t t' : ℝ} (A : AnalyticData (F.diagramAt t))
    (A' : AnalyticData (F.diagramAt t'))
    {J : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t) D₀.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At t') D₀.d)}
    (hJ : A.IsPath J) (hr : (F.diagramAt t).IsMinusRegular 3 J)
    (hJ' : A'.IsPath J') (hr' : (F.diagramAt t').IsMinusRegular 3 J')
    (s : TamedSystem (F.diagramAt t).lower (F.diagramAt t).upper)
    (s' : TamedSystem (F.diagramAt t').lower (F.diagramAt t').upper) (x : D₀.Generator) :
    signedFull (F.diagramAt t).lower (F.diagramAt t).upper s J (F.generatorAt t x) =
      signedFull (F.diagramAt t').lower (F.diagramAt t').upper s' J' (F.generatorAt t' x) := by
  classical
  have hex : ∀ u, ∃ L, (F.dataAt A₀ u).IsPath L ∧ (F.diagramAt u).IsMinusRegular 3 L := fun u =>
    let h := (F.diagramAt u).holdsForGenericPath_isMinusRegular hk (F.dataAt A₀ u)
    let ⟨L, hL, _⟩ := (F.dataAt A₀ u).toNearlySymmetricData.exists_of_holdsForGenericPath h h
    ⟨L, hL⟩
  choose L hL hLr using hex
  have hsys := fun u => nonempty_tamedSystem (D := F.diagramAt u)
  set v : ℝ → ℤ := fun u =>
    signedFull (F.diagramAt u).lower (F.diagramAt u).upper (hsys u).some (L u) (F.generatorAt u x)
    with hv
  -- any data, path and system at a parameter give the value there
  have hval : ∀ {u : ℝ} (B : AnalyticData (F.diagramAt u))
      {K : EndomorphismPath 𝓘(ℝ, Fin D₀.d → ℂ) (SymmetricProductSpace (F.At u) D₀.d)},
      B.IsPath K → (F.diagramAt u).IsMinusRegular 3 K →
      ∀ r : TamedSystem (F.diagramAt u).lower (F.diagramAt u).upper,
        signedFull (F.diagramAt u).lower (F.diagramAt u).upper r K (F.generatorAt u x) = v u :=
    fun {u} B {K} hK hKr r =>
      (signedFull_eq_of_orientations B hK (fun _ h => isTamedPath_of_isPath h)
        (fun _ h => isTamedPath_of_isPath h) (hsys u).some r _).trans
        (signedFull_eq_of_two_data (D := F.diagramAt u) hk B (F.dataAt A₀ u) (hsys u).some
          hK hKr (hL u) (hLr u) _)
  have hlc : IsLocallyConstant v := (IsLocallyConstant.iff_eventually_eq v).2 fun u => by
    filter_upwards [eventually_exists_signedFull_eq F A₀ hk (hL u) (hLr u) (hsys u).some]
      with u' ⟨K, r, hK, hKr, hKx⟩
    exact (hval (F.dataAt A₀ u') hK hKr r).symm.trans (hKx x)
  exact (hval A hJ hr s).trans ((hlc.apply_eq_of_preconnectedSpace t t').trans
    (hval A' hJ' hr' s').symm)

end FurtherProofs.DInvariant.FarFloer.Signs.Degeneration

end
