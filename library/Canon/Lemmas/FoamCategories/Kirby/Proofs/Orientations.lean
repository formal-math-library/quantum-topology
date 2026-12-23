/-
The homology of a framed link in renormalized degrees does not depend on its orientation.
-/
import Canon.FoamCategories.Kirby.ColouredHomology.Proofs.Fixes.Independent
import Canon.Lemmas.KhovanovStudies.KirbyShift.Orientation
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.FurtherNotions.AlternatingFraming
import Canon.Lemmas.FurtherNotions.CableSpaces

/-!
# Renormalized homology does not depend on orientations

Reversing components of a framed link moves its homology by half the change of the framing number.
So in the degrees moved by half the framing number the homology of a link, and of each alternating
cable of it, depends neither on the orientations nor on the numbering of the components.

## Main results

* `FoamCat.KirbyColour.orientationShift_eq_framingNumber`: the shift is half the framing number.
* `FoamCat.KirbyColour.nonempty_iso_of_orientationShift`: cables of isotopic framed links have the
  same homology in the degrees so moved.
* `FoamCat.KirbyColour.nonempty_equiv_of_isotopicB`: so have the links their renormalized homology.
-/

noncomputable section

open CategoryTheory Lasagna
open scoped Manifold DirectSum Matrix

namespace FoamCat.KirbyColour

variable {n n' : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
  {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- **The shift is half the framing number**: for the alternating cable with `m i` parallels of the
`i`-th component, along any tube in space that presents the link. -/
theorem orientationShift_eq_framingNumber (T : Knot.Tube K) (hK : K.toSphere.IsotopicB L.toLink)
    (hT : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) (m : Fin n → ℕ) :
    orientationShift L (fun i => ((m i % 2 : ℕ) : ℤ)) =
      ((GlTwo.framingNumber (framedCable T m) : ℚ) / 2,
        -((GlTwo.framingNumber (framedCable T m) : ℚ) / 2)) := by
  rw [FurtherNotions.KirbyColour.framingNumber_framedCable T hT m]
  have h : L.toLink.linkingMatrix L.framing = K.toSphere.linkingMatrix L.framing := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · simp [Knot.Link.linkingMatrix]
    · simpa [Knot.Link.linkingMatrix, hij] using (hK.sphereLinkingNumber_eq i j).symm
  simp only [orientationShift, h]

/-- An isomorphism of sums that moves the summands gives isomorphisms of the summands. -/
private theorem nonempty_summand_equiv {ι R : Type} [DecidableEq ι] [CommRing R] {V W : ι → Type}
    [∀ p, AddCommGroup (V p)] [∀ p, Module R (V p)] [∀ p, AddCommGroup (W p)]
    [∀ p, Module R (W p)] (θ : (⨁ p, V p) ≃ₗ[R] ⨁ p, W p) {s : ι → ι}
    (hs : Function.Injective s)
    (h : ∀ p v, ∃ w, θ (DirectSum.of V p v) = DirectSum.of W (s p) w) (p : ι) :
    Nonempty (V p ≃ₗ[R] W (s p)) := by
  let f : V p →ₗ[R] W (s p) :=
    DirectSum.component R ι W (s p) ∘ₗ θ.toLinearMap ∘ₗ DirectSum.lof R ι V p
  have hf : ∀ v, f v = θ (DirectSum.of V p v) (s p) := fun v => rfl
  have key : ∀ y, θ y (s p) = f (y p) := fun y => by
    induction y using DirectSum.induction_on with
    | zero => simp
    | add a b ha hb => simp [ha, hb]
    | of q v =>
      rcases eq_or_ne q p with rfl | hq
      · rw [DirectSum.of_eq_same, hf]
      · obtain ⟨w, hw⟩ := h q v
        rw [hw, DirectSum.of_eq_of_ne _ _ _ fun e => hq (hs e).symm,
          DirectSum.of_eq_of_ne _ _ _ (Ne.symm hq), map_zero]
  refine ⟨LinearEquiv.ofBijective f ⟨fun v v' hv => ?_, fun w => ?_⟩⟩
  · obtain ⟨w, hw⟩ := h p v
    obtain ⟨w', hw'⟩ := h p v'
    rw [hf, hf, hw, hw', DirectSum.of_eq_same, DirectSum.of_eq_same] at hv
    exact DirectSum.of_injective p (θ.injective (by rw [hw, hw', hv]))
  · refine ⟨θ.symm (DirectSum.of W (s p) w) p, ?_⟩
    rw [← key, LinearEquiv.apply_symm_apply, DirectSum.of_eq_same]

/-- The reversal of the parameter of a parallel, as a linear automorphism. -/
private def turnCLE (b : Bool) : (ℝ × ℂ) ≃L[ℝ] (ℝ × ℂ) :=
  bif b then (ContinuousLinearEquiv.neg ℝ).prodCongr (.refl ℝ ℂ) else .refl ℝ (ℝ × ℂ)

private theorem turnCLE_apply (b : Bool) (t : ℝ) (w : ℂ) :
    turnCLE b (t, w) = (Knot.Link.flip b t, w) := by
  cases b <;> rfl

/-- A tube of the link with components renumbered and reversed that has the same parallels at real
places, framed alike. -/
private theorem exists_turned (T : Knot.Tube K) (e : Fin n' ≃ Fin n) (ε : Fin n' → Bool) :
    ∃ T₀ : Knot.Tube ((K.sublink e.toEmbedding).reorient ε), ∀ j p,
      T₀ j p = T (e j) (turnCLE (ε j) p) := by
  obtain ⟨T₀, h⟩ :=
    FurtherNotions.KirbyColour.exists_reflected (T.relabel e.toEmbedding ε) fun j => !ε j
  refine ⟨T₀, fun j ⟨t, w⟩ => ?_⟩
  rw [h, Knot.Tube.relabel_apply]
  cases hε : ε j <;> simp [turnCLE]

/-- Equal curves have equal tangent vectors. -/
private theorem tangent_congr {α β : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : α = β) (t c : ℝ) :
    (⟨α t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) α t (1 : ℝ)⟩ :
      TangentBundle (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        ⟨β t, c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) β t (1 : ℝ)⟩ := by
  subst h
  rfl

/-- The cables along the two tubes consist of the same parallels with independent directions. -/
private theorem isFlippedPair_turned (T : Knot.Tube K) (e : Fin n' ≃ Fin n) {ε : Fin n' → Bool}
    {T₀ : Knot.Tube ((K.sublink e.toEmbedding).reorient ε)}
    (h₀ : ∀ j p, T₀ j p = T (e j) (turnCLE (ε j) p)) (m : Fin n → ℕ) :
    IsFlippedPair T.toSphere (framedCable T m) (framedCable T₀ fun j => m (e j)) := by
  have h := isPlaced_framedCable T₀ fun j => m (e j)
  have hT : ∀ j, (T₀.toSphere j : ℝ × ℂ → _) = T.toSphere (e j) ∘ turnCLE (ε j) := fun j =>
    funext fun p => congrArg Knot.stereoInv (h₀ j p)
  have hflip (b : Bool) (t : ℝ) : Knot.Link.flip b t = (bif b then -1 else 1) * t := by
    cases b <;> simp [Knot.Link.flip]
  let f : (Parallel fun j => m (e j)) ≃ Parallel m :=
    Equiv.sigmaCongrLeft (β := fun i => Fin (m i)) e
  have hf (a) : (a.2 : ℕ) = (f a).2 := rfl
  refine ⟨Parallel fun j => m (e j), inferInstance, fun a => e a.1, fun a => (copyRadius a.2 : ℂ),
    fun a => parallelSign a.2, fun a => (bif ε a.1 then -1 else 1) * parallelSign a.2,
    fun _ => Complex.ofReal_im _, fun _ => norm_copyRadius_lt_one _,
    (isPlaced_framedCable T m).reindex f (fun _ => rfl)
      (fun a => congrArg (fun i : ℕ => (copyRadius i : ℂ)) (hf a))
      fun a => congrArg parallelSign (hf a), ?_⟩
  refine ⟨fun a => ?_, fun a b hab => h.place_injective a b (e.injective hab), ?_, ?_⟩
  · have := parallelSign_mul_self (a.2 : ℕ)
    cases ε a.1 <;> simpa using this
  · have hcurve : ∀ a : Parallel fun j => m (e j),
        (fun s => T₀.toSphere a.1 (parallelSign a.2 * s, (copyRadius a.2 : ℂ))) = fun s =>
          T.toSphere (e a.1) ((bif ε a.1 then -1 else 1) * parallelSign a.2 * s,
            (copyRadius a.2 : ℂ)) := fun a => funext fun s => by
      rw [hT, Function.comp_apply, turnCLE_apply, hflip, mul_assoc]
    have key (a : Parallel fun j => m (e j)) (t c : ℝ) := tangent_congr (hcurve a) t c
    rw [h.tangents_eq]
    exact Set.ext fun v => exists_congr fun a => exists_congr fun t => exists_congr fun c =>
      and_congr_right fun _ => by rw [key a t c]
  · have key : ∀ (j : Fin n') (r : ℂ) (t : ℝ), T₀.toSphere.parallelField r Complex.I j t =
        T.toSphere.parallelField r Complex.I (e j) (Knot.Link.flip (ε j) t) := fun j r t => by
      show tangentMap _ _ (T₀.toSphere j) _ = tangentMap _ _ (T.toSphere (e j)) _
      rw [hT, tangentMap_comp_at _ ((T.toSphere.contMDiff (e j)).mdifferentiable (by simp) _)
        ((Knot.Tube.contMDiff_cle _).mdifferentiable (by simp) _)]
      refine congrArg _ (Bundle.TotalSpace.ext (turnCLE_apply _ _ _) (heq_of_eq ?_))
      refine (Knot.Tube.mfderiv_cle (turnCLE (ε j)) (t, r) ((0 : ℝ), Complex.I)).trans ?_
      cases ε j
      exacts [rfl, Prod.ext neg_zero rfl]
    rw [h.framing_eq]
    ext v
    constructor
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, _, key _ _ _⟩
    · rintro ⟨a, t, rfl⟩
      exact ⟨a, Knot.Link.flip (ε a.1) t, by rw [key, Knot.Link.flip_flip]⟩

variable {k : Type} [Field k] [CharZero k] {A A' : Theory.{0} k 2}
  {L' : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n'}

/-- The value of a cabling functor at tensor powers is the homology of the framed cable. -/
private theorem nonempty_powers_equiv {T : Knot.Tube K} {Φ : MultilinearFunctor k n}
    (hΦ : IsKhovanovCablingFunctor A T Φ)
    {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hΨ : IsColourExtension Φ.toFunctor Ψ) (m : Fin n → ℕ) (p : ℤ × ℤ) :
    Nonempty (Ψ.obj (fun i => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 (m i))) p ≃ₗ[k]
      A.space (framedCable T m) p) := by
  obtain ⟨η, -⟩ := hΦ.exists_cableIso
  obtain ⟨ρ⟩ := hΨ.restriction
  have e := η 0 m p
  rw [show shiftedDegree (0 : Fin n → ℤ) p = p by simp [shiftedDegree]] at e
  exact ⟨((GradedObject.eval p).mapIso (ρ.app (powers k 0 m))).toLinearEquiv.trans e⟩

/-- **Renormalized homology does not depend on orientations**: framed links that are isotopic after
renumbering and reversing components have the same homology, and so have their alternating cables,
in bidegrees that agree after the shift by half the framing number. -/
theorem nonempty_iso_of_orientationShift {e : Fin n' ≃ Fin n} {ε : Fin n' → Bool}
    (hL : ((L.toLink.sublink e.toEmbedding).reorient ε).IsotopicB L'.toLink)
    (hf : ∀ j, L'.framing j = L.framing (e j)) (m : Fin n → ℕ)
    {G G' : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    (hG : IsColouredKhR A L
      (fun i => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 (m i))) G)
    (hG' : IsColouredKhR A' L'
      (fun j => (colourEmbedding k).obj (ShiftedDottedTL.obj k 0 (m (e j)))) G')
    {p p' : ℤ × ℤ} (hp : Prod.map Int.cast Int.cast p +
        orientationShift L (fun i => ((m i % 2 : ℕ) : ℤ)) =
      Prod.map Int.cast Int.cast p' +
        orientationShift L' (fun j => ((m (e j) % 2 : ℕ) : ℤ))) :
    Nonempty (G p ≅ G' p') := by
  obtain ⟨K, T, hK, hT, Φ, Ψ, hΦ, hact, hΨ, value⟩ := hG
  have hA := hΦ.isFoamKhRAlgebra
  have hA' := GlTwo.isKhRTwo_of_isFoamKhRAlgebra hA
  obtain ⟨T₀, h₀⟩ := exists_turned T e ε
  have hK₀ : ((K.sublink e.toEmbedding).reorient ε).toSphere.IsotopicB L'.toLink :=
    (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl)).trans
      (((hK.sublink e.toEmbedding).reorient ε).trans hL)
  have hT₀ : ∀ j, (T₀.corePair j).linkingNumber 0 1 = L'.framing j := fun j => by
    have h : T₀.corePair j = (T.corePair (e j)).reorient fun _ => ε j :=
      Knot.Link.ext fun c t => by
        simp [Knot.Tube.corePair, h₀, turnCLE_apply, Knot.Link.reorient]
    rw [h, Knot.Link.linkingNumber_reorient_of_eq (ε := fun _ => ε j) (i := 0) (j := 1) _ rfl,
      hT, hf]
  obtain ⟨Φ₀, hΦ₀⟩ := exists_isCablingFunctor_isKhRTwo hA' T₀ 0
  obtain ⟨Ψ₀, hΨ₀⟩ := exists_isColourExtension_multilinear Φ₀
  have h₁ : IsKhovanovCablingFunctor A T₀ Φ₀ :=
    ⟨hA, exists_isCableIso_congr (fun t m p => by simp [cableDegree]) hΦ₀.exists_cableIso⟩
  obtain ⟨θ, hθ, -⟩ := hA'.exists_tubeFlips
    (fun Z => LinearOrder.lift' (Fintype.equivFin _) (Equiv.injective _)) T.toSphere
  have hfl := isFlippedPair_turned T e h₀ m
  obtain ⟨e₁⟩ := value p
  obtain ⟨e₂⟩ := nonempty_powers_equiv hΦ hΨ m p
  obtain ⟨e₃⟩ := nonempty_summand_equiv (θ _ _ hfl)
    (s := flipDegree (flipNumber (framedCable T m) (framedCable T₀ fun j => m (e j))))
    (fun q q' h => by simpa [flipDegree] using h) (hθ _ _ hfl) p
  obtain ⟨e₄⟩ := nonempty_powers_equiv h₁ hΨ₀ (fun j => m (e j)) p'
  obtain ⟨e₅⟩ := nonempty_iso_of_isColouredKhR (H := Ψ₀.obj _)
    ⟨_, T₀, hK₀, hT₀, Φ₀, Ψ₀, h₁, h₁.actsByCobordisms, hΨ₀, fun _ => ⟨Iso.refl _⟩⟩ hG' p'
  have hdeg :
      flipDegree (flipNumber (framedCable T m) (framedCable T₀ fun j => m (e j))) p = p' := by
    rw [orientationShift_eq_framingNumber T hK hT m,
      orientationShift_eq_framingNumber T₀ hK₀ hT₀ fun j => m (e j)] at hp
    have h₁ := congrArg Prod.fst hp
    have h₂ := congrArg Prod.snd hp
    simp only [Prod.fst_add, Prod.snd_add, Prod.map_fst, Prod.map_snd] at h₁ h₂
    have h : GlTwo.framingNumber (framedCable T₀ fun j => m (e j)) -
        GlTwo.framingNumber (framedCable T m) = 2 * (p.1 - p'.1) := by
      have : ((GlTwo.framingNumber (framedCable T₀ fun j => m (e j)) : ℤ) : ℚ) -
          GlTwo.framingNumber (framedCable T m) = 2 * (p.1 - p'.1) := by linarith
      exact_mod_cast this
    have h' : p.2 + (p.1 - p'.1) = p'.2 := by
      have : (p.2 : ℚ) + (p.1 - p'.1) = p'.2 := by linarith
      exact_mod_cast this
    rw [flipNumber, h, Int.mul_ediv_cancel_left _ two_ne_zero, flipDegree]
    exact Prod.ext (by simp) h'
  rw [hdeg] at e₃
  exact ⟨e₁ ≪≫ (e₂.trans (e₃.trans e₄.symm)).toModuleIso ≪≫ e₅⟩

omit [CharZero k] in
/-- The renormalized homology of a link is its homology in the moved bidegrees. -/
private theorem nonempty_renormalized_equiv
    {G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} (h : IsRenormalizedSum L G H Finset.univ)
    (p : ℤ × ℤ) :
    Nonempty (H (Prod.map Int.cast Int.cast p + orientationShift L) ≃ₗ[k] G 1 p) := by
  obtain ⟨e⟩ := h (Prod.map Int.cast Int.cast p + orientationShift L)
  let : Unique {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity Finset.univ i.1 ∧
      Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) =
        Prod.map Int.cast Int.cast p + orientationShift L} :=
    { default := ⟨(1, p), fun _ _ => rfl, rfl⟩
      uniq := fun ⟨⟨a, q⟩, ha, hq⟩ => by
        obtain rfl : a = 1 := funext fun l => ha l (Finset.mem_univ l)
        have h : (Prod.map Int.cast Int.cast q : ℚ × ℚ) = Prod.map Int.cast Int.cast p :=
          add_right_cancel hq
        obtain rfl : q = p := Int.cast_injective.prodMap Int.cast_injective h
        rfl }
  exact ⟨e.trans (LinearEquiv.piUnique k _)⟩

omit [CharZero k] in
/-- It is zero in the other bidegrees. -/
private theorem subsingleton_renormalized
    {G : (Fin n → Fin 2) → GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
    {H : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)} (h : IsRenormalizedSum L G H Finset.univ)
    {P : ℚ × ℚ} (hP : ∀ p : ℤ × ℤ, Prod.map Int.cast Int.cast p + orientationShift L ≠ P) :
    Subsingleton (H P) := by
  obtain ⟨e⟩ := h P
  have : IsEmpty {i : (Fin n → Fin 2) × (ℤ × ℤ) // IsSublinkParity Finset.univ i.1 ∧
      Prod.map Int.cast Int.cast i.2 + orientationShift L (fun l => ((i.1 l).val : ℤ)) = P} :=
    ⟨fun ⟨⟨a, q⟩, ha, hq⟩ => hP q (by
      obtain rfl : a = 1 := funext fun l => ha l (Finset.mem_univ l)
      exact hq)⟩
  exact e.toEquiv.subsingleton

/-- **The renormalized homology of a link does not depend on its orientation**: isotopic framed
links, whose components carry neither order nor orientation, have the same renormalized homology. -/
theorem nonempty_equiv_of_isotopicB (h : L.IsotopicB L')
    {H H' : GradedObject (ℚ × ℚ) (ModuleCat.{0} k)}
    (hH : IsRenormalizedKirbyKhR A L H Finset.univ)
    (hH' : IsRenormalizedKirbyKhR A' L' H' Finset.univ) (P : ℚ × ℚ) :
    Nonempty (H P ≃ₗ[k] H' P) := by
  obtain ⟨G, hG, value⟩ := hH
  obtain ⟨G', hG', value'⟩ := hH'
  obtain rfl : n' = n := by simpa using Fintype.card_congr h.choose
  obtain ⟨d, hd⟩ : ∃ d : ℤ, orientationShift L - orientationShift L' = ((d : ℚ), -(d : ℚ)) := by
    obtain ⟨e, ε, hx⟩ := KhovanovStudies.KirbyShift.exists_orientationShift_eq h
    rw [hx, ← KhovanovStudies.KirbyShift.orientationShift_reorient L fun i => ε (e.symm i)]
    exact KhovanovStudies.KirbyShift.exists_orientationShift_sub_eq L _ 1
  have hp : ∀ p : ℤ × ℤ, (Prod.map Int.cast Int.cast p : ℚ × ℚ) + orientationShift L =
      Prod.map Int.cast Int.cast (p + (d, -d)) + orientationShift L' := fun p => by
    rw [sub_eq_iff_eq_add'.1 hd]
    ext <;> simp <;> ring
  by_cases hP : ∃ p : ℤ × ℤ, Prod.map Int.cast Int.cast p + orientationShift L = P
  · obtain ⟨p, rfl⟩ := hP
    obtain ⟨e₁⟩ := nonempty_renormalized_equiv value p
    obtain ⟨e₂⟩ := nonempty_renormalized_equiv value' (p + (d, -d))
    obtain ⟨e, ε, hi, hf⟩ := h
    obtain ⟨e₃⟩ := nonempty_iso_of_orientationShift hi hf (fun _ => 1) (G := G 1) (G' := G' 1)
      (by simpa [sublinkLabels] using hG 1) (by simpa [sublinkLabels] using hG' 1) (hp p)
    rw [← hp] at e₂
    exact ⟨(e₁.trans e₃.toLinearEquiv).trans e₂.symm⟩
  · have := subsingleton_renormalized value fun p h => hP ⟨p, h⟩
    have := subsingleton_renormalized value' (P := P) fun p h => hP ⟨p - (d, -d), by
      rw [hp, sub_add_cancel, h]⟩
    exact ⟨LinearEquiv.ofSubsingleton _ _⟩

end FoamCat.KirbyColour

end
