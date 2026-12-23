import Canon.Bridge.Proofs.Kontsevich.Integral
import Canon.Lemmas.Kontsevich.Pairing.Sum

/-!
# The Kontsevich integral of a Morse knot: period one and period `2π`

Some proofs take the Kontsevich integral of knots `Canon.Knot` of period one, as a relation
between a knot and a series of chord diagrams; the official integral `Kontsevich.integral` is a
function of the knots of period `2π`. The change of parameter `t ↦ 2πt` is a bijection between the
two kinds of knots, and under it the numbers of critical points, the pairings, their chord diagrams
and the integrals agree.

## Main results

* `Published3.Links.KontsevichIntegral.hump_agreement`
* `Published3.Links.KontsevichIntegral.numCriticalPoints_agreement`
* `Published3.Links.KontsevichIntegral.exists_pairings_equiv`
* `Published3.Links.KontsevichIntegral.pairingWord_agreement`
* `Published3.Links.KontsevichIntegral.isKontsevichIntegral_iff`
-/

noncomputable section

open scoped Manifold
open Real ChordDiagram
open Canon.FiniteType (Skeleton ChordSpace FramedChordSpace)

namespace Published3.Links.KontsevichIntegral

/-! ### Unframed chord diagrams -/

section Diagrams

variable {k d : ℕ}

/-- A chord diagram on circles has an isolated chord in one library exactly when it has one in the
other. -/
theorem hasIsolatedChord_ofOther_iff (D : Canon.FiniteType.ChordDiagram (Skeleton.circles k) d) :
    (OnCircles.ofOther D).HasIsolatedChord ↔ D.HasIsolatedChord := by
  refine ⟨fun h => ?_, OnCircles.hasIsolatedChord_ofOther⟩
  obtain ⟨w, hw, c, a, s, v, hc, hs⟩ := OnCircles.hasIsolatedChord_iff_exists.1 h
  obtain ⟨hcode, hD⟩ := OnCircles.exists_mk_of_mem hw
  have hcard : (flat w).toFinset.card = d := by
    have := OnCircles.order_ofOther D
    rw [← hD, OnCircles.order_mk, ← length_flat] at this
    have := hcode.length_flat
    rw [List.card_toFinset]
    omega
  obtain ⟨_, f, hf, hfS, hsurj⟩ := exists_naming hcard
  obtain ⟨u, hu⟩ := exists_words (fun a ha => (hsurj a ha).imp fun _ h => h.2) w
    fun a ha => List.mem_toFinset.2 ha
  have hu2 : ∀ b, ∑ c, (u c).count b = 2 := fun b => by
    rw [sum_circles, ← isCode_iff_flat.1 hcode (f b) (List.mem_toFinset.1 (hfS b).1), count_flat]
    exact Finset.sum_congr rfl fun c _ => by rw [hu c, List.count_map_of_injective _ _ hf]
  obtain rfl : .mk ⟨u, hu2⟩ = D :=
    OnCircles.ofOther_injective ((OnCircles.ofOther_mk_eq hcode _ f hf hu).trans hD)
  rw [hu c] at hc
  obtain ⟨b, l, hbl, rfl, hl⟩ := List.map_eq_cons_iff.1 hc
  obtain ⟨s', l', rfl, rfl, hl'⟩ := List.map_eq_append_iff.1 hl
  obtain ⟨b', v', rfl, hb', rfl⟩ := List.map_eq_cons_iff.1 hl'
  obtain rfl := hf hb'
  refine Canon.FiniteType.ChordDiagram.hasIsolatedChord_mk.2
    ⟨b', Sum.inl c, [], s', v', .of_eq (by simpa using hbl), fun x hx => ?_⟩
  rw [← List.count_map_of_injective _ _ hf]
  exact hs _ (List.mem_map_of_mem hx)

variable (R : Type*) [CommRing R]

/-- The unframed chord diagrams with `d` chords of the one library embed in the space of unframed
chord diagrams of the other. -/
theorem ofUnframed_injective : Function.Injective (Space.ofUnframed k d R) := by
  have hle : fourTerm R k ⊔ oneTerm R k ≤ LinearMap.ker
      (ChordSpace.ofFramed R ∘ₗ Finsupp.linearCombination R (Space.framedOf k d R)) := by
    refine sup_le ((Space.fourTerm_le_ker_framedOf k d R).trans (LinearMap.ker_le_ker_comp _ _))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.comp_apply,
      Finsupp.linearCombination_single, one_smul]
    by_cases h : D.order = d
    · obtain ⟨D', rfl⟩ := OnCircles.exists_ofOther_eq D h
      rw [Space.framedOf_ofOther, ChordSpace.ofFramed_ofDiagram]
      exact ChordSpace.satisfiesOneTerm_ofDiagram R D' ((hasIsolatedChord_ofOther_iff D').1 hD)
    · rw [Space.framedOf, dif_neg h, map_zero]
  let g : ReducedSpace R k →ₗ[R] ChordSpace R (Skeleton.circles k) d := Submodule.liftQ _ _ hle
  refine Function.LeftInverse.injective (g := g) fun x => ?_
  refine LinearMap.congr_fun (f := g ∘ₗ Space.ofUnframed k d R) (g := LinearMap.id)
    (ChordSpace.linearMap_ext fun D => ?_) x
  rw [LinearMap.comp_apply, Space.ofUnframed_ofDiagram, LinearMap.id_apply]
  refine (Submodule.liftQ_apply _ _ _).trans ?_
  rw [LinearMap.comp_apply, Finsupp.linearCombination_single, one_smul, Space.framedOf_ofOther,
    ChordSpace.ofFramed_ofDiagram]

/-- Different series of unframed chord diagrams of the one library are different in the other. -/
theorem ofUnframedTerms_injective :
    Function.Injective (Completed.ofUnframedTerms (k := k) (R := R)) := fun _ _ h =>
  funext fun m => ofUnframed_injective R (congrArg Subtype.val (congrFun h m))

end Diagrams

/-! ### Morse knots -/

/-- **The hump.** The hump of period one is the official hump, run with period one and raised by
one half. -/
theorem hump_agreement (t : ℝ) :
    Canon.Kontsevich.hump.curve t =
      Kontsevich.hump 0 (2 * π * t) + EuclideanSpace.single 2 (1 / 2) := by
  show Canon.Kontsevich.humpCurve t = Kontsevich.humpCurve (2 * π * t) + _
  ext j
  fin_cases j <;> simp [Kontsevich.humpCurve, Canon.Kontsevich.humpCurve, Kontsevich.humpHeight]

variable (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)

/-- **Critical points.** The change of parameter keeps the number of critical points of the height
on a knot. -/
theorem numCriticalPoints_agreement :
    K.toPeriodOneKnot.numCriticalPoints = Kontsevich.numCritical K 0 :=
  Knot.Link.numCriticalPoints_toPeriodOne K 0

variable {K} {m : ℕ} {τ : Fin m → ℝ}

/-- The curves of period one of a knot of period `2π`. -/
theorem curve_toPeriodOneKnot (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1) :
    (fun _ : Fin 1 => K.toPeriodOneKnot.curve) = Kontsevich.periodOneCurve K :=
  funext fun i => by rw [Subsingleton.elim i 0]; rfl

/-- **Pairings.** At a decreasing sequence `τ` of regular levels of a Morse knot, the official
pairings on the component of `τ` correspond to the choices of a horizontal chord of the knot of
period one at each of the levels: a pairing corresponds to its chords at `τ`. -/
theorem exists_pairings_equiv (hK : K.IsMorse) (hτ : τ ∈ Kontsevich.integral.levels K m) :
    ∃ e : Kontsevich.Pairing K τ ≃
        Canon.Kontsevich.pairings (fun _ : Fin 1 => K.toPeriodOneKnot.curve) τ,
      ∀ P, P.chord ⟨τ, mem_connectedComponentIn hτ⟩ = Kontsevich.scalePairing (e P).1 := by
  have hc : (2 * π : ℝ) ≠ 0 := by positivity
  rw [curve_toPeriodOneKnot]
  let C : Set (Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)) :=
    {Q | ∀ j, Kontsevich.integral.IsChord K (τ j) (Q j)}
  let f : Canon.Kontsevich.pairings (Kontsevich.periodOneCurve K) τ → C :=
    fun P => ⟨Kontsevich.scalePairing P.1, fun j => (Kontsevich.isChord_iff K _ _).1 (P.2 j)⟩
  have hf : Function.Bijective f := by
    refine ⟨fun P Q h => Subtype.ext (Kontsevich.scalePairing_injective (congrArg Subtype.val h)),
      fun Q => ?_⟩
    let P : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ) := fun j =>
      (((Q.1 j).1.1, (Q.1 j).1.2 / (2 * π)), ((Q.1 j).2.1, (Q.1 j).2.2 / (2 * π)))
    have hP : Kontsevich.scalePairing P = Q.1 := funext fun j => by
      simp only [Kontsevich.scalePairing, Kontsevich.scalePoint, P, mul_div_cancel₀ _ hc]
    refine ⟨⟨P, fun j => (Kontsevich.isChord_iff K _ _).2 ?_⟩, Subtype.ext hP⟩
    have h := Q.2 j
    rwa [← hP] at h
  let g : Kontsevich.Pairing K τ ≃ C := Equiv.ofBijective _
    (Kontsevich.Pairing.bijective_chord hK hτ ⟨τ, mem_connectedComponentIn hτ⟩)
  exact ⟨g.trans (Equiv.ofBijective f hf).symm, fun P =>
    (congrArg Subtype.val ((Equiv.ofBijective f hf).apply_symm_apply (g P))).symm⟩

/-- **The chord diagram of a pairing.** If the chord word of a choice `Q` of chords of the knot of
period one is drawn with the chords of the official pairing `P`, its class is the class of `P`. -/
theorem pairingWord_agreement (P : Kontsevich.Pairing K τ)
    {Q : Fin m → (Fin 1 × ℝ) × (Fin 1 × ℝ)}
    (hQ : P.chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩ = Kontsevich.scalePairing Q) :
    P.diagramAt ⟨τ, mem_connectedComponentIn P.mem_levels⟩ =
        OnCircles.ofOther (.mk (Canon.Kontsevich.pairingWord Q)) ∧
      P.diagram = ReducedSpace.of ℂ (OnCircles.ofOther (.mk (Canon.Kontsevich.pairingWord Q))) := by
  have hmem : Q ∈ Canon.Kontsevich.pairings (Kontsevich.periodOneCurve K) τ := fun j => by
    refine (Kontsevich.isChord_iff K _ _).2 ?_
    have h := P.isChord_chord ⟨τ, mem_connectedComponentIn P.mem_levels⟩ j
    rwa [hQ] at h
  have h : P.diagramAt ⟨τ, mem_connectedComponentIn P.mem_levels⟩ =
      OnCircles.ofOther (.mk (Canon.Kontsevich.pairingWord Q)) := by
    rw [Kontsevich.Pairing.diagramAt, hQ]
    exact (Kontsevich.ofOther_pairingDiagram K P.mem_levels.1 hmem).symm
  exact ⟨h, congrArg (ReducedSpace.of ℂ) h⟩

/-- **The Kontsevich integral.** A series of chord diagrams is the Kontsevich integral of a knot of
period one exactly when the knot is a Morse knot and the series is the official integral of the
knot. -/
theorem isKontsevichIntegral_iff (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1)
    (Z : ∀ m, ChordSpace ℂ Skeleton.circle m) :
    K.toPeriodOneKnot.IsKontsevichIntegral Z ↔
      K.IsMorse ∧ Completed.ofUnframedTerms (k := 1) Z = Kontsevich.integral K := by
  have key : ∀ Y, K.toPeriodOneKnot.IsKontsevichIntegral Y → K.IsMorse ∧
      Completed.ofUnframedTerms (k := 1) Y = Kontsevich.integral K := fun Y hY =>
    have hK : K.IsMorse := (Knot.Link.isMorse_toPeriodOne_iff K).1 hY.1
    ⟨hK, Kontsevich.ofUnframedTerms_eq_integral_of_hasIntegral K hK
      (curve_toPeriodOneKnot K ▸ hY.2)⟩
  refine ⟨key Z, fun ⟨hK, hZ⟩ => ?_⟩
  obtain ⟨Y, hY⟩ := Canon.Knot.exists_isKontsevichIntegral
    (K := K.toPeriodOneKnot) ((Knot.Link.isMorse_toPeriodOne_iff K).2 hK)
  rwa [ofUnframedTerms_injective ℂ (hZ.trans (key Y hY).2.symm)]

end Published3.Links.KontsevichIntegral
