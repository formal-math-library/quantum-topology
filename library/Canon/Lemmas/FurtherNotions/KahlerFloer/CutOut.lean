/-
Transversality of strips as surjectivity of the linearised equation.
-/
import Canon.Lemmas.FurtherNotions.KahlerFloer.IndexUnique
import Canon.Lemmas.FurtherProofs.SeidelSmith.Index.Framing

/-!
# Strips that are cut out transversally

A strip is cut out transversally with index `n` exactly when the linearised equation, in any frame
along it, is onto and has `n` independent solutions that span all of them.

## Main results

* `EmbeddedKahler.exists_isFraming_iff`: framings without added unknowns.
* `EmbeddedKahler.isCutOutWithIndex_iff`
-/

open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation SingularInstanton
open scoped Manifold ContDiff

namespace EmbeddedKahler

section Framing

variable {U T : Type*} [AddCommGroup U] [Module ℝ U] [AddCommGroup T] [Module ℝ T]
  {U0 : Submodule ℝ U} {T0 : Submodule ℝ T} {Q0 : Set (U → ℝ)} {D : U → T}

/-- **Framings without added unknowns.**  They are the coordinates of the kernel of a map that is
onto. -/
theorem exists_isFraming_iff (hD : IsLinearMap ℝ fun u : U0 => D u)
    (hQ : ∀ q ∈ Q0, ∃ ℓ : U →ₗ[ℝ] ℝ, ∀ u, q u = ℓ u)
    (hs : ∀ u ∈ U0, (∀ q ∈ Q0, q u = 0) → u = 0) (n : ℕ) :
    (∃ b : Border U T, b.m = 0 ∧ b.n = n ∧ b.IsFraming D U0 T0 Q0) ↔
      SurjOn D U0 T0 ∧ ∃ v : Fin n → U, LinearIndependent ℝ v ∧
        {u | u ∈ U0 ∧ D u = 0} = Submodule.span ℝ (range v) := by
  constructor
  · rintro ⟨⟨m, n, ψ, Q, M⟩, hm, rfl, -, -, hadd, hsmul, hb⟩
    obtain rfl : m = 0 := hm
    have hb' : ∀ f ∈ T0, ∀ y : Fin n → ℝ, ∃! u, u ∈ U0 ∧ D u = f ∧ Q u = y := fun f hf y => by
      obtain ⟨⟨ξ, q⟩, ⟨hξ, he⟩, hu⟩ := hb f hf y
      have h1 : ∀ η (q' : Fin 0 → ℝ), Border.extend D ψ Q M (η, q') = (D η, Q η) := fun η q' => by
        rw [Subsingleton.elim q' 0]
        simp [Border.extend]
      have h2 := (h1 ξ q).symm.trans he
      exact ⟨ξ, ⟨hξ, congrArg Prod.fst h2, congrArg Prod.snd h2⟩, fun η ⟨hη, h3, h4⟩ =>
        congrArg Prod.fst (hu (η, q) ⟨hη, (h1 η q).trans (Prod.ext h3 h4)⟩)⟩
    refine ⟨fun f hf => ?_, ?_⟩
    · obtain ⟨ξ, ⟨hξ, h, -⟩, -⟩ := hb' f hf 0
      exact ⟨ξ, hξ, h⟩
    let K : Submodule ℝ U0 := LinearMap.ker hD.mk'
    let q : K →ₗ[ℝ] (Fin n → ℝ) :=
      { toFun := fun ξ => Q ξ.1
        map_add' := fun ξ η => hadd _ ξ.1.2 _ η.1.2
        map_smul' := fun c ξ => hsmul c _ ξ.1.2 }
    have hq : Function.Bijective q := by
      refine ⟨fun ξ η h => ?_, fun y => ?_⟩
      · exact Subtype.ext (Subtype.ext ((hb' 0 T0.zero_mem (q ξ)).unique ⟨ξ.1.2, ξ.2, rfl⟩
          ⟨η.1.2, η.2, h.symm⟩))
      · obtain ⟨ξ, ⟨hξ, h, hy⟩, -⟩ := hb' 0 T0.zero_mem y
        exact ⟨⟨⟨ξ, hξ⟩, h⟩, hy⟩
    let β := Module.Basis.ofEquivFun (LinearEquiv.ofBijective q hq)
    let L : K →ₗ[ℝ] U := U0.subtype ∘ₗ K.subtype
    refine ⟨L ∘ β, β.linearIndependent.map' L (LinearMap.ker_eq_bot.2
      (Subtype.val_injective.comp Subtype.val_injective)), ?_⟩
    rw [range_comp, ← Submodule.map_span, β.span_eq]
    ext ξ
    exact ⟨fun h => ⟨⟨⟨ξ, h.1⟩, h.2⟩, trivial, rfl⟩, fun ⟨η, _, e⟩ => e ▸ ⟨η.1.2, η.2⟩⟩
  · rintro ⟨hsurj, v, hv, hK⟩
    set K := Submodule.span ℝ (range v)
    have hK' : ∀ k : K, k.1 ∈ U0 ∧ D k = 0 := fun k => hK.ge k.2
    have : FiniteDimensional ℝ K := FiniteDimensional.span_of_finite ℝ (finite_range v)
    have hn : Module.finrank ℝ K = n := by simpa using finrank_span_eq_card hv
    obtain ⟨f, hf, hfb⟩ := SeidelSmith.StripIndex.exists_coordinates (K := K)
      (S := {f | ∃ q ∈ Q0, ∀ k : K, f k = q k})
      fun k hk => Subtype.ext (hs _ (hK' k).1 fun q hq => by
        obtain ⟨ℓ, hℓ⟩ := hQ q hq
        rw [hℓ]
        exact hk (ℓ ∘ₗ K.subtype) ⟨q, hq, fun k => (hℓ k).symm⟩)
    choose q hq hfq using hf
    choose ℓ hℓ using fun i => hQ (q i) (hq i)
    refine ⟨⟨0, Module.finrank ℝ K, Fin.elim0, fun ξ i => q i ξ, 0⟩, rfl, hn, fun j => j.elim0, hq,
      fun ξ _ η _ => funext fun i => ?_, fun c ξ _ => funext fun i => ?_, fun g hg y => ?_⟩
    · exact (hℓ i _).trans ((map_add _ _ _).trans (congrArg₂ _ (hℓ i _).symm (hℓ i _).symm))
    · exact (hℓ i _).trans ((map_smul _ _ _).trans (congrArg (c • ·) (hℓ i _).symm))
    obtain ⟨ξ, hξ, rfl⟩ := hsurj hg
    obtain ⟨k, hk⟩ := hfb.2 fun i => y i - ℓ i ξ
    have he : ∀ u (p : Fin 0 → ℝ), Border.extend D Fin.elim0 (fun ξ i => q i ξ) 0 (u, p) =
        (D u, fun i => ℓ i u) := fun u p => by
      rw [Subsingleton.elim p 0]
      simp [Border.extend, hℓ]
    have hf' : ∀ (k' : K) i, f i k' = ℓ i k' := fun k' i => (hfq i k').trans (hℓ i k')
    refine ⟨(ξ + k, 0), ⟨U0.add_mem hξ (hK' k).1,
      (he _ _).trans (Prod.ext ?_ (funext fun i => ?_))⟩,
      fun ⟨η, p⟩ ⟨hη, h⟩ => Prod.ext ?_ (Subsingleton.elim _ _)⟩
    · exact (hD.map_add ⟨ξ, hξ⟩ ⟨k, (hK' k).1⟩).trans (by rw [(hK' k).2, add_zero])
    · have h1 := congrFun hk i
      simp only [hf'] at h1
      simp [h1]
    · have h2 := (he η p).symm.trans h
      have h3 : η - ξ ∈ K := hK.le ⟨U0.sub_mem hη hξ, (hD.map_sub ⟨η, hη⟩ ⟨ξ, hξ⟩).trans
        (sub_eq_zero.2 (congrArg Prod.fst h2))⟩
      have h4 : (⟨η - ξ, h3⟩ : K) = k := hfb.1 (hk.symm ▸ funext fun i => by
        have h5 : ℓ i η = y i := congrFun (congrArg Prod.snd h2) i
        simp [hf', h5])
      exact sub_eq_iff_eq_add'.1 (congrArg Subtype.val h4)

end Framing

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X} {Tα Tβ : Set X}
  {x y : X} {φ : WhitneyClass Tα Tβ x y} {u : C(Metric.closedBall (0 : ℂ) 1, X)} {r : StripRep d X}

/-- **Cut out transversally means onto.**  In any frame along the strip the linearised equation is
onto, with `n` independent solutions that span all of them. -/
theorem isCutOutWithIndex_iff (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin d → ℂ) J) (hr : r.IsOver φ)
    (hm : ∀ q ∈ strip, r.map q = diskExtension u (stripPoint q)) (hl : r.IsLinearization J)
    (n : ℕ) :
    IsCutOutWithIndex J φ u n ↔ SurjOn (r.operator J) (stripSections d) (stripTargets d) ∧
      ∃ v : Fin n → ℝ × ℝ → Fin d → ℂ, LinearIndependent ℝ v ∧
        {ξ | ξ ∈ stripSections d ∧ r.operator J ξ = 0} = Submodule.span ℝ (range v) := by
  have h := exists_isFraming_iff (U0 := sectionSubmodule d) (T0 := targetSubmodule d)
    (Q0 := stripForms d) (isLinearMap_operator r J) (fun q ⟨p, ℓ, _, h⟩ =>
      ⟨ℓ.toLinearMap ∘ₗ LinearMap.proj p, fun ξ => congrFun h ξ⟩) (fun ξ hξ h => ?_) n
  · refine Iff.trans ⟨fun ⟨r', b, hr', hm', hl', h0, hn, hb⟩ => ?_, fun ⟨b, h0, hn, hb⟩ =>
      ⟨r, b, hr, hm, hl, h0, hn, hb⟩⟩ h
    have h1 := isFraming_transport (isSmoothlyOver_of_isOver hr') (isSmoothlyOver_of_isOver hr)
      (c := 0) (fun p hp => by simpa using (hm p hp).trans (hm' p hp).symm) hJ hl' hl hb
    exact ⟨b.transport (r'.reframe r 0) (r.reframe r' (-0)), h0, hn, h1⟩
  · refine funext fun p => funext fun j => ?_
    by_cases hp : p ∈ strip
    swap
    · rw [hξ.1.1 p hp]
      rfl
    have h1 : ∀ ℓ : ℂ →L[ℝ] ℝ, ℓ (ξ p j) = 0 := fun ℓ =>
      h _ ⟨p, ℓ.comp (ContinuousLinearMap.proj j), hp, rfl⟩
    exact Complex.ext (h1 Complex.reCLM) (h1 Complex.imCLM)

end EmbeddedKahler
