/-
Finitely many discs of index one of each domain at a path that is regular in low index.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.NearbyPaths.Proofs.Compactness
import Canon.Lemmas.FloerAnalysis.CONT.Persistence
import Canon.Lemmas.FloerAnalysis.CONT.TrivialisedConstant
import Canon.Lemmas.FloerAnalysis.Flavours.Proofs.StrongContinuation

/-!
# Discs of index one at a path that is regular in low index

On a diagram with one basepoint let a set of generators be closed under classes of discs, and let
the non-constant discs of index at most one of a path of the data between these generators be
regular.  Then each exponent at the marked points has finitely many unparametrised discs of index
one: otherwise infinitely many of them would have translates that converge to one disc, near which
there is only one orbit.  So the counts of the flavours on the set are those of a regular path.

## Main results

* `FurtherTheory.FloerNaturality.IsLowRegular.finite_disc_of_exponent`: one exponent.
* `FurtherTheory.FloerNaturality.IsLowRegular.finite_levelDisc`: one multiplicity at the basepoint,
  with a domain antichain.
* `FurtherTheory.FloerNaturality.IsLowRegular.hasFiniteSupport_setCount`: all discs, with a strong
  domain antichain.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Function Filter Metric HeegaardFloer HeegaardFloer.PathCoefficients
  HeegaardFloer.ModuliTransport FloerAnalysis FloerAnalysis.Degeneration

noncomputable section

namespace FurtherTheory.FloerNaturality.IsLowRegular

variable {D : PointedDiagram} {A : AnalyticData D} {p : ℝ≥0∞} [Fact (1 ≤ p)] {S : Set D.Generator}
  {J : D.target.Path D.d}
  (hreg : IsLowRegular p S J) (hp : 2 < p) (hp' : p ≠ ⊤) (hJ : A.IsPath J) (hk : D.k = 1)
  (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Cls D.lower D.upper x y) → y ∈ S)
  {l : ℕ} {w : Fin l → D.Surface} (hw : range w = A.marked)

omit [Fact (1 ≤ p)] in
include hJ hw in
/-- Discs have non-negative multiplicities at the marked points. -/
theorem nonneg_disc {x y : D.Generator} (t : Disc D.lower D.upper J x y) (i : Fin l) (r : ℤ)
    (hr : IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (w i) t.1.1 r) : 0 ≤ r := by
  obtain ⟨u, hu, -⟩ := t.2.2
  exact GLUA.isClassMultiplicity_nonneg A.toNearlySymmetricData hJ hu
    (A.mem_offCurves_of_range_eq hw i) hr

include hreg hp hp' hJ hk hS hw

/-- **Finitely many discs of one exponent.**  From a generator of `S` there are finitely many
unparametrised discs of index one with given multiplicities at the marked points. -/
theorem finite_disc_of_exponent {x : D.Generator} (hx : x ∈ S) (y : D.Generator) (k : Fin l →₀ ℕ) :
    Finite {t : Disc D.lower D.upper J x y // exponent D.lower D.upper w t.1.1 = k} := by
  by_contra hinf
  rw [not_finite_iff_infinite] at hinf
  set f := Infinite.natEmbedding {t : Disc D.lower D.upper J x y //
    exponent D.lower D.upper w t.1.1 = k}
  choose u hu hO using fun n => (f n).1.2.2
  have hsm : ∀ (a b : D.Generator) (φ : Cls D.lower D.upper a b),
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        a.1 b.1 φ, IsSmoothUpToBoundary 𝓘(ℝ, Fin D.d → ℂ) u ∧
          HasExponentialEnds 𝓘(ℝ, Fin D.d → ℂ) u a.1 b.1 := fun a b φ u hu =>
    isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hu.2.choose hu.2.choose_spec.2
  have H : IsNearbyPaths A
      (fun _ : ℝ => Diffeomorph.refl 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d) ∞)
      (fun _ : ℕ => 0) (fun _ => J) 0 J atTop :=
    ⟨tendsto_const_nhds, tendsto_const_nhds, Eventually.of_forall fun _ => hJ.1,
      Eventually.of_forall fun _ s hs q hq => by
        rw [pullbackPath_refl]
        exact ContinuousLinearMap.ext (hJ.2.1 s hs q hq), Eventually.of_forall fun _ => hsm⟩
  have hnc : ∀ {φ : Cls D.lower D.upper x y},
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower)) (torus (range ∘ D.upper))
        x.1 y.1 φ, ∃ z z', u z ≠ u z' := fun {φ} hμ u hu =>
    CPT.not_forall_eq_of_isMaslovIndex_one
      (fun ν hν => (TR.existsUnique_isMaslovIndex φ).unique hν hμ) hu.2.choose hu.2.choose_spec.1
  obtain ⟨σ, ψ, v, v₀, hσ, hψ, hv₀, hne₀, hv, hlim⟩ := H.exists_tendsto_translate_of_exponent
    A.toNearlySymmetricData.isTrivialisedFamily_refl (empty_subset _) hJ hk hp hp' hS hreg hw hx
    (i := id) tendsto_id (φ := fun n => (f n).1.1.1) (μ := fun _ => 1) (fun n => (f n).1.1.2)
    (fun _ => le_rfl) (fun n => (f n).2) hu fun n => hnc (f n).1.1.2 _ (hu n)
  have hμ : IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) ψ 1 := hψ 0 ▸ (f (σ 0)).1.1.2
  obtain ⟨_, _, _, _, _, _, h, ξ, hξ, hsurj, -, hdim, -⟩ := Persistence.exists_regular_chart A
    (J₀ := ⟨J, hJ⟩) hp hp' (A.hasDiscIndex hp hp')
    (fun a b u hu => isSmoothUpToBoundary_and_hasExponentialEnds_of_isPath A hJ hu.1 hu.2) hv₀ hne₀
    (hreg x hx y (hS x hx y ⟨ψ⟩) ψ 1 hμ le_rfl v₀ hv₀ hne₀) hμ
  -- the discs near the limit are one orbit
  obtain ⟨U, hU, hev⟩ := Persistence.exists_nhds_isTranslate A (J₀ := ⟨J, hJ⟩) hp hp' h
    (l := (atTop : Filter ℕ)) (J := fun _ => J) (fun _ => hJ.1) tendsto_const_nhds (hsm x y ψ)
    (Eventually.of_forall fun _ => hsm x y ψ) hv₀ hne₀ hξ hsurj (by exact_mod_cast hdim)
  obtain ⟨-, hone⟩ := hev.exists
  obtain ⟨K, hK⟩ := eventually_atTop.1 (hlim.eventually hU)
  have hmem : ∀ n, v n ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
      (torus (range ∘ D.upper)) x.1 y.1 ψ := fun n => by
    obtain ⟨t, ht⟩ := GLUB.exists_translate_eq (hv n)
    exact ht ▸ translate_mem_moduliSpace (hψ n ▸ hu (σ n)) t
  have htr := hone (v K) ⟨hmem K, hK K le_rfl⟩ (v (K + 1)) ⟨hmem _, hK _ K.le_succ⟩
  have hset : (f (σ K)).1.2.1 = (f (σ (K + 1))).1.2.1 := (hO _).trans <|
    (hv K).setOf_eq.symm.trans <| htr.setOf_eq.symm.trans <| (hv (K + 1)).setOf_eq.trans (hO _).symm
  have hext : ∀ {t t' : Disc D.lower D.upper J x y}, t.1.1 = t'.1.1 → t.2.1 = t'.2.1 → t = t' := by
    rintro ⟨⟨φ, hφ⟩, O, hO⟩ ⟨⟨φ', hφ'⟩, O', hO'⟩ h h'
    dsimp only at h h'
    subst h h'
    rfl
  exact (hσ K.lt_succ_self).ne
    (f.injective (Subtype.ext (hext ((hψ K).trans (hψ (K + 1)).symm) hset)))

/-- **Finitely many discs of one multiplicity** at the basepoint between two generators, with a
domain antichain. -/
theorem finite_levelDisc (hanti : FlavourLevels.HasDomainAntichain D S) (m : Fin D.k)
    {x y : D.Generator} (hx : x ∈ S) (hy : y ∈ S) (n : ℤ) :
    Finite (DiscLevels.LevelDisc D.lower D.upper (D.w m) J x y n) :=
  DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x y)
    (fun t => exponent D.lower D.upper w t.1.1)
    (hreg.finite_disc_of_exponent hp hp' hJ hk hS hw hx y)
    (fun t => IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) (D.w m) t.1.1 n)
    fun t t' ht ht' => A.exponent_eq_of_le hk m hw hanti hx hy t.1.2 t'.1.2
      (nonneg_disc hJ hw t) (nonneg_disc hJ hw t') ht ht'

/-- **The counts have finite support** on a set with a strong domain antichain. -/
theorem hasFiniteSupport_setCount (hanti : FlavourLevels.HasStrongDomainAntichain D S)
    (m : Fin D.k) : FlavourLevels.HasFiniteSupport (FlavourLevels.setCount D m J S) where
  neg := FlavourLevels.setCount_of_neg m J S
  finite x y := by
    have : Finite {t : Disc D.lower D.upper J x.1 y.1 // True} :=
      DiscLevels.finite_of_exponent_antichain (T := Disc D.lower D.upper J x.1 y.1)
        (fun t => exponent D.lower D.upper w t.1.1)
        (hreg.finite_disc_of_exponent hp hp' hJ hk hS hw x.2 y.1) (fun _ => True)
        fun t t' _ _ => A.exponent_eq_of_le_of_strong hw hanti x.2 y.2 t.1.2 t'.1.2
          (nonneg_disc hJ hw t) (nonneg_disc hJ hw t')
    have hfin : Finite (Disc D.lower D.upper J x.1 y.1) :=
      Finite.of_equiv _ (Equiv.subtypeUnivEquiv fun _ => trivial)
    refine (DiscLevels.finite_setOf_exists_isClassMultiplicity
      (fun t : Disc D.lower D.upper J x.1 y.1 => t.1.1) (D.w_notMem m)).subset fun n hn => ?_
    replace hn : DiscLevels.count D.lower D.upper (D.w m) J x.1 y.1 n ≠ 0 := hn
    have hn0 : 0 ≤ n := not_lt.1 fun h => hn (DiscLevels.count_of_neg _ _ h)
    rw [DiscLevels.levelCount_eq_natCard D.isCurveFamily_lower D.isCurveFamily_upper D.crosses
      (D.w_notMem m) hn0 inferInstance] at hn
    obtain ⟨⟨t, ht⟩⟩ := (Nat.card_ne_zero.1 fun h => hn (by rw [h, Nat.cast_zero])).1
    exact ⟨t, ht⟩

end FurtherTheory.FloerNaturality.IsLowRegular
