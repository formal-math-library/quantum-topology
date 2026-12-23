/-
The homology of the framed cables along two tubes of one framed link.
-/
import Canon.Lemmas.FoamCategories.Kirby.CablingRelations.Presentations2.Transport
import Canon.Lemmas.Knot.TubeAmbientFamily
import Canon.Lemmas.Knot.TubeDiscFamily
import Canon.Lemmas.Knot.TubeFlip
import Canon.Lemmas.Lasagna.PlaceTurns

/-!
# The cables along two tubes of a framed link

Tubes of isotopic links of space with the same linking numbers of components and parallels differ
by an isotopy of space and reflections of some discs.  The first carries the framed cables along;
a reflection negates the fields of the parallels, which half turns round these undo.  So the framed
cables of two such tubes have isomorphic homologies in every lasagna algebra.

## Main results

* `FurtherNotions.KirbyColour.exists_reflected`: a tube with the discs of some components reflected.
* `FurtherNotions.KirbyColour.isMappedTo_framedCable_of_turn`: a diffeomorphism that turns the discs
  about the parallels carries the framed cable to that of the reflected tube.
* `FurtherNotions.KirbyColour.nonempty_space_framedCable_equiv`: the homologies of the framed cables.
-/

noncomputable section

open FoamCat.KirbyColour
open scoped Manifold ContDiff Topology ComplexConjugate
open Lasagna (copyRadius)
open Set Filter

namespace FurtherNotions.KirbyColour

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The sphere `S³`. -/
private abbrev S3 : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {n : ℕ}

/-- A tube with the discs of some components reflected is a tube. -/
theorem exists_reflected {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (ε : Fin n → Bool) :
    ∃ T₀ : Knot.Tube L, ∀ i (t : ℝ) (w : ℂ), T₀ i (t, w) = T i (t, if ε i then w else conj w) := by
  refine ⟨{ toFun := fun i => if ε i then T i else T.conj i
            contMDiff' := fun i => by split; exacts [T.contMDiff i, T.conj.contMDiff i]
            periodic' := fun i t w => by split; exacts [T.periodic i t w, T.conj.periodic i t w]
            mfderiv_injective' := fun i p => by
              have key : ∀ b : Bool, Function.Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3)
                  (if b then T i else T.conj i) p) := fun b => by
                cases b
                exacts [T.conj.mfderiv_injective i p, T.mfderiv_injective i p]
              exact key (ε i)
            injective' := fun i j s t w w' h => ?_
            core' := fun i t => by split; exacts [T.core i t, T.conj.core i t] },
    fun i t w => by cases hε : ε i <;> simp [hε]⟩
  have h' : T i (s, if ε i then w else conj w) = T j (t, if ε j then w' else conj w') := by
    cases hi : ε i <;> cases hj : ε j <;> simp [hi, hj] at h ⊢ <;> exact h
  obtain ⟨rfl, hw, hk⟩ := T.injective h'
  refine ⟨rfl, ?_, hk⟩
  cases hi : ε i <;> simp [hi] at hw <;> first | exact hw | exact (starRingEnd ℂ).injective hw

variable {L L' : Knot.Link (𝓡 3) E3 n} {T T₀ : Knot.Tube L} {ε : Fin n → Bool}

/-- **The framed cable of a reflected tube**: a diffeomorphism of the sphere that extends one of
space which acts on the discs of a tube, on the reflected components by point reflections near the
parallels, and by the identity near those of the others, carries the framed cable of the tube to
that of the reflected one. -/
theorem isMappedTo_framedCable_of_turn
    (hT₀ : ∀ i (t : ℝ) (w : ℂ), T₀ i (t, w) = T i (t, if ε i then w else conj w))
    {h : E3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ E3} {Ξ : S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3}
    (hΞ : ∀ x, Ξ (Knot.stereoInv x) = Knot.stereoInv (h x)) {σ : Fin n → ℂ → ℂ}
    (hσ : ∀ i (t : ℝ) (w : ℂ), h (T i (t, w)) = T i (t, σ i w)) (m : Fin n → ℕ)
    (hm : ∀ i, ∀ j < m i, σ i =ᶠ[𝓝 (copyRadius j : ℂ)]
      fun w => if ε i then w else 2 * copyRadius j - w) :
    (framedCable T m).IsMappedTo Ξ (framedCable T₀ m) := by
  have hreal : ∀ i (t r : ℝ), T₀ i (t, (r : ℂ)) = T i (t, (r : ℂ)) := fun i t r => by
    rw [hT₀]
    cases ε i <;> simp
  have hpoint : ∀ (a : Parallel m) (t : ℝ),
      h (T a.1 (t, (copyRadius a.2 : ℂ))) = T a.1 (t, (copyRadius a.2 : ℂ)) := fun a t => by
    rw [hσ, (hm a.1 a.2 a.2.2).self_of_nhds]
    cases ε a.1 <;> simp [two_mul]
  refine isMappedTo_framedCable_of_parallels hΞ m (fun a t => ?_) fun a t => ?_
  · exact (hreal _ _ _).trans (hpoint _ _).symm
  · set r : ℂ := (copyRadius a.2 : ℂ)
    set B : ℝ × ℂ → ℝ × ℂ := fun q => (q.1, if ε a.1 then q.2 else 2 * r - conj q.2) with hB
    have he : (Ξ ∘ T.toSphere a.1 : ℝ × ℂ → S3) =ᶠ[𝓝 (t, r)] T₀.toSphere a.1 ∘ B := by
      filter_upwards [(continuousAt_snd (p := (t, r))).eventually (hm a.1 a.2 a.2.2)] with q hq
      show Ξ (Knot.stereoInv (T a.1 (q.1, q.2))) = Knot.stereoInv (T₀ a.1 (B q))
      rw [hΞ, hσ, hq, hT₀]
      cases ε a.1 <;> simp [r, map_ofNat]
    have hBd : HasMFDerivAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) B (t, r)
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).prod
          ((if ε a.1 then ContinuousLinearMap.id ℝ ℂ
              else -Complex.conjCLE.toContinuousLinearMap).comp
            (ContinuousLinearMap.snd ℝ ℝ ℂ))) := by
      refine (hasMFDerivAt_fst (t, r)).prodMk ?_
      cases hε : ε a.1
      · have h1 : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => 2 * r - conj w) r
            (-Complex.conjCLE.toContinuousLinearMap) :=
          hasMFDerivAt_iff_hasFDerivAt.2 (Complex.conjCLE.hasFDerivAt.const_sub _)
        simp only [Bool.false_eq_true, if_false]
        exact HasMFDerivAt.comp (t, r) h1 (hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (t, r))
      · simp only [if_true]
        exact hasMFDerivAt_snd (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℂ)) (t, r)
    have hBr : B (t, r) = (t, r) := by
      simp only [B, r]
      cases ε a.1 <;> simp [two_mul]
    have hd : ∀ (T' : Knot.Tube L) (q : ℝ × ℂ), MDifferentiableAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ))
        (𝓡 3) (T'.toSphere a.1) q := fun T' q =>
      (T'.toSphere.contMDiff a.1).mdifferentiable (by simp) q
    show tangentMap _ _ _ (tangentMap _ _ (T.toSphere a.1) ⟨(t, r), ((0 : ℝ), Complex.I)⟩) =
      tangentMap _ _ (T₀.toSphere a.1) ⟨(t, r), ((0 : ℝ), Complex.I)⟩
    rw [← tangentMap_comp_at _ (Ξ.mdifferentiable (by simp) _) (hd T _)]
    refine Eq.trans (b := tangentMap (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (T₀.toSphere a.1 ∘ B)
      ⟨(t, r), ((0 : ℝ), Complex.I)⟩) (Bundle.TotalSpace.ext he.self_of_nhds
        (heq_of_eq (DFunLike.congr_fun he.mfderiv_eq ((0 : ℝ), Complex.I)))) ?_
    rw [tangentMap_comp_at _ (hd T₀ _) hBd.mdifferentiableAt]
    refine congrArg _ (Bundle.TotalSpace.ext hBr (heq_of_eq ?_))
    show mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) B (t, r)
      ((0 : ℝ), Complex.I) = _
    rw [hBd.mfderiv]
    refine Prod.ext rfl ?_
    cases hε : ε a.1
    · show -Complex.conjCLE Complex.I = Complex.I
      simp
    · rfl

/-- **The homology of the framed cables is that of the framed link**: if two links of space are
isotopic and their components have the same linking numbers with their parallels, the framed cables
along a tube of the one and a tube of the other have isomorphic homologies. -/
theorem nonempty_space_framedCable_equiv {k : Type} [CommRing k] {N : ℕ}
    (A : Lasagna.Theory.{0} k N) (h : L.IsotopicB L') (T : Knot.Tube L) (T' : Knot.Tube L')
    (hlk : ∀ i, (T.corePair i).linkingNumber 0 1 = (T'.corePair i).linkingNumber 0 1)
    (m : Fin n → ℕ) (p : ℤ × ℤ) :
    Nonempty (A.space (framedCable T m) p ≃ₗ[k] A.space (framedCable T' m) p) := by
  obtain ⟨ε, Θ, hΘ, hΘT⟩ := Knot.Tube.exists_supportedFamily_of_linkingNumber_eq h T T' hlk
  obtain ⟨T₀, hT₀⟩ := exists_reflected T ε
  obtain ⟨ρ, hρ⟩ := Lasagna.exists_placeTurns
  let M : ℕ := Finset.univ.sup m
  let σ : Fin n → ℝ → ℂ → ℂ := fun i => if ε i then fun _ w => w else ρ M
  have hσ : ∀ i, Manifold.IsSupportedFamily (Metric.ball (0 : ℂ) 1) (σ i) := fun i => by
    simp only [σ]
    split
    · exact .refl _
    · exact (hρ M).1
  obtain ⟨Λ, hΛ, hΛT⟩ := T.exists_supportedFamily_of_discFamily hσ
  obtain ⟨g, Ξ, hg, hi, hΞ⟩ := hΛ.exists_sphereEnd
  obtain ⟨g', Ξ', hg', hi', hΞ'⟩ := hΘ.exists_sphereEnd
  refine ⟨(A.transport Ξ (Lasagna.preserves_of_isotopicRefl hi) _ _
    (isMappedTo_framedCable_of_turn hT₀ (h := g) (fun x => by rw [hΞ, hg]) (σ := fun i => σ i 1)
      (fun i t w => by rw [hg, hΛT]) m fun i j hj => ?_) p).trans
    (A.transport Ξ' (Lasagna.preserves_of_isotopicRefl hi') _ _
      (isMappedTo_framedCable (h := g') (fun i t w hw => ?_) (fun x => by rw [hΞ', hg']) m) p)⟩
  · simp only [σ]
    split
    · rfl
    · exact ((hρ M).2.2 j (hj.trans_le (Finset.le_sup (Finset.mem_univ i)))).1
  · rw [hg', hT₀]
    exact hΘT i t w hw

end FurtherNotions.KirbyColour

end
