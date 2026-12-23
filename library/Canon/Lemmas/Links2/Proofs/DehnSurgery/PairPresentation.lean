import Canon.Bridge.Proofs.Lescop.KnotPresentation
import Canon.DehnSurgery.PairPresentation
import Canon.Lemmas.Knot.ClaspCurve
import Canon.Lemmas.Knot.OrientedLongitude

/-!
# Surgery presentations of a knot in a 3-manifold: the proofs' version and the official one

The proofs present a closed oriented 3-manifold with a knot and a tube of the knot by a framed link
of the 3-sphere whose last component becomes the knot. The link, its framings and the framing of the
knot are arbitrary. The official notion is the special case of an algebraically split link whose
other components have the framings `1` and `-1`, for the knot with its `0`-framing; there the first
component becomes the knot.

The presentations of the proofs record what a surgery does to the groups and to the surgeries on the
knot. Those of the official notion are given by a map of the sphere to the manifold, the surgery.

## Main results

* `IsGivenBy`: a presentation of the proofs is given by a surgery map.
* `exists_isGivenBy`: every surgery map and solid torus give a presentation of the proofs.
* `isPairPresentation_iff`: the official presentations are the presentations of the proofs that are
  given by a surgery map and satisfy the three conditions on the link and on the framings.
-/

noncomputable section

open scoped Manifold ContDiff unitInterval
open FundamentalGroup

namespace Published2.Links.DehnSurgery

private abbrev S3 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : BordismB.ClosedOrientedManifold 3} {K : Knot.Link (𝓡 3) M.carrier 1}
  {T : Knot.Tube K}

/-- A presentation of the proofs is given by the map `g` of the sphere to the manifold: `g` is the
surgery along the parallels of the components other than the last, it restricts to the map of the
presentation between the complements, and it carries the solid torus of the last component to the
solid torus of the knot. -/
structure IsGivenBy (P : Lescop.KnotPresentation M T) (g : S3 → M.carrier) : Prop where
  isSurgeryMap : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3)
    (P.tube.sublink Fin.castSuccEmb) (fun _ => 0) (fun _ => 1) M.orientation g
  map_eq (y : P.link.complement) : (P.map y : M.carrier) = g y
  tube_eq (x : ℝ × ℂ) : T 0 x = g (P.tube (Fin.last P.n) x)

/-- A surgery map and the solid torus of the last component give a presentation. -/
theorem exists_isGivenBy {n : ℕ} {L : Knot.Link (𝓡 3) S3 (n + 1)} {U : Knot.Tube L}
    {g : S3 → M.carrier} (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hg : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (U.sublink Fin.castSuccEmb)
      (fun _ => 0) (fun _ => 1) M.orientation g)
    (hT : ∀ x, T 0 x = g (U (Fin.last n) x)) :
    ∃ (P : Lescop.KnotPresentation M T) (e : Fin (P.n + 1) ≃ Fin (n + 1)),
      e (Fin.last P.n) = Fin.last n ∧ (∀ i x, P.tube i x = U (e i) x) ∧ IsGivenBy P g := by
  have hU' : ∀ i x, U.sublink Fin.castSuccEmb i x = U i.castSucc x := fun _ _ => rfl
  have : SimplyConnectedSpace S3 :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨f, hf, hfg⟩ := hg.exists_map_complement hU' hT
  obtain ⟨δ, hδ⟩ := T.exists_path_transport_radial 0 one_pos
    (y := f (U.basePoint (Fin.last n))) (by
      rw [hf, Complex.ofReal_one, hT]
      rfl)
  have hloop : ∀ a c : ℤ, fundamentalGroupMulEquivOfPath δ (FundamentalGroup.map f _
      (fromPath (Path.Homotopic.Quotient.mk (U.torusLoop (Fin.last n) a c)))) =
      fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a c)) := fun a c =>
    hδ a c ((U.torusLoop (Fin.last n) a c).map f.continuous) fun s => by
      rw [Complex.ofReal_one, one_mul, hT]
      exact hf _
  refine ⟨{
    n := n
    link := L
    framing := fun i => (U.corePair i).sphereLinkingNumber 0 1
    tube := U
    preserves := hU
    framing_eq := fun _ => rfl
    isSurgery := Lescop.isSurgery_of_isOrientedDehnSurgery_tube hg.isOrientedDehnSurgery
      fun i => by rw [add_zero]; rfl
    isSurgery_knot := fun m N hN => ?_
    map := f
    path := δ
    map_surjective := (hfg _).1
    map_meridianClass := hloop 1 0
    map_parallelClass := hloop 0 1
    map_ker := (hfg _).2 }, Equiv.refl _, rfl, fun _ _ => rfl, hg, hf, hT⟩
  obtain ⟨g₂, hg₂⟩ := (Manifold3.isOrientedDehnSurgery_iff_exists_isSurgeryMap _ _ _ _ _).1 hN
  have h := hg.snoc hU hU' hT hg₂
  have hq : (Fin.snoc (fun _ : Fin n => (1 : ℤ)) 1 : Fin (n + 1) → ℤ) = fun _ => 1 :=
    funext (Fin.lastCases (by simp) fun i => by simp)
  rw [hq] at h
  exact Lescop.isSurgery_of_isOrientedDehnSurgery_tube h.isOrientedDehnSurgery
    (Fin.lastCases (by simp) fun i => by simp)

/-- The parallel of a component in a tube whose disc coordinate is conjugated is the same. -/
private theorem corePair_eq {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] {m n : ℕ} {L : Knot.Link (𝓡 3) N m}
    {L' : Knot.Link (𝓡 3) N n} {U : Knot.Tube L} {U' : Knot.Tube L'} {i : Fin m} {j : Fin n}
    (c : Bool) (h : ∀ x, U i x = U' j (Knot.Tube.discConjIf c x)) :
    U.corePair i = U'.corePair j :=
  Knot.Link.ext fun a t => by
    change U i (t, ((a : ℕ) : ℂ)) = U' j (t, ((a : ℕ) : ℂ))
    rw [h, ← Complex.ofReal_natCast, Knot.Tube.discConjIf_ofReal]

/-- **Official presentations are special presentations of the proofs.** A framed link `L` of the
sphere is an official surgery presentation of the knot `K` in `M` exactly if it is algebraically
split, its components other than the first have the framings `1` and `-1`, and `L` with its first
component moved to the end is the framed link of a presentation in the sense of the proofs, given by
a surgery map, of a zero-framed tube around `K`. -/
theorem isPairPresentation_iff {l : ℕ} (L : Knot.IntFramedLink (𝓡 3) S3 (l + 1))
    (K : Knot.Link (𝓡 3) M.carrier 1) :
    DehnSurgery.IsPairPresentation L M.orientation K ↔
      (∀ i j, i ≠ j → L.toLink.sphereLinkingNumber i j = 0) ∧
      (∀ i : Fin l, L.framing i.succ = 1 ∨ L.framing i.succ = -1) ∧
      ∃ (K' : Knot.Link (𝓡 3) M.carrier 1) (T : Knot.Tube K') (P : Lescop.KnotPresentation M T)
        (e : Fin (P.n + 1) ≃ Fin (l + 1)) (g : S3 → M.carrier),
        K'.carrier = K.carrier ∧ T.IsZeroFramed ∧ IsGivenBy P g ∧ e (Fin.last P.n) = 0 ∧
          (∀ i t, P.link i t = L.toLink (e i) t) ∧ ∀ i, P.framing i = L.framing (e i) := by
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨U, g, K', T, hf, hg, hT, h0, hK⟩
    obtain ⟨c, hc⟩ := U.exists_conjOn_preserves (Manifold.sphereOrientation 3)
    let c' : Fin (l + 1) → Bool := Fin.cons (c 0) fun _ => false
    let U' := (U.conjOn c').sublink (finRotate (l + 1)).toEmbedding
    have hl : ∀ x, U' (Fin.last l) x = U 0 (Knot.Tube.discConjIf (c 0) x) := fun x => by
      change U.conjOn c' (finRotate (l + 1) (Fin.last l)) x = _
      rw [finRotate_last]
      rfl
    have hs : ∀ (i : Fin l) x, U' i.castSucc x = U i.succ x := fun i x => by
      change U.conjOn c' (finRotate (l + 1) i.castSucc) x = _
      rw [finRotate_apply, Fin.coeSucc_eq_succ]
      rfl
    have hU' : U'.PreservesOrientation (Manifold.sphereOrientation 3) := by
      refine Fin.lastCases ?_ fun i => ?_
      · rw [show (U' (Fin.last l) : ℝ × ℂ → S3) = U.conjOn c 0 from funext hl]
        exact hc 0
      · rw [show (U' i.castSucc : ℝ × ℂ → S3) = U i.succ from funext (hs i)]
        exact hg.2.1 i
    have hT' : ∀ x, T.conjOn (fun _ => c 0) 0 x = g (U' (Fin.last l) x) := fun x => by
      rw [hl, ← hT]
      rfl
    obtain ⟨P, e, he, hP, hPg⟩ := exists_isGivenBy hU'
      (hg.of_equiv (U'.sublink Fin.castSuccEmb) (Equiv.refl _) hs) hT'
    have hP' : ∀ i, (P.tube i : ℝ × ℂ → S3) = U.conjOn c' (finRotate (l + 1) (e i)) := fun i =>
      funext (hP i)
    refine ⟨K', _, P, e.trans (finRotate (l + 1)), g, hK, fun i => ?_, hPg, ?_, fun i t => ?_,
      fun i => ?_⟩
    · rw [Subsingleton.elim i 0, ((T.conjOn _).parallelHomology_eq_one_iff 0 rfl (T.parallelLoop 0)
        fun s => (T.conjOn_apply_one _ 0 _).symm)]
      exact h0 0
    · rw [Equiv.trans_apply, he, finRotate_last]
    · rw [← P.tube.core, hP', Knot.Tube.core]
      rfl
    · rw [← P.framing_eq, corePair_eq _ fun x => congrFun (hP' i) x, hf]
      rfl
  · rintro ⟨K', T, P, e, g, hK, h0, hP, he, hl, hf⟩
    have hL : P.link.sublink e.symm.toEmbedding = L.toLink := Knot.Link.ext fun i t => by
      change P.link (e.symm i) t = _
      rw [hl, e.apply_symm_apply]
    obtain ⟨U, hU⟩ : ∃ U : Knot.Tube L.toLink, ∀ i x, U i x = P.tube (e.symm i) x := by
      rw [← hL]
      exact ⟨P.tube.sublink e.symm.toEmbedding, fun _ _ => rfl⟩
    have hπ : ∀ i : Fin l, ∃ j : Fin P.n, j.castSucc = e.symm i.succ := fun i =>
      Fin.exists_castSucc_eq.2 fun h => Fin.succ_ne_zero i (by rw [← he, ← h, e.apply_symm_apply])
    choose π hπ using hπ
    refine ⟨U, g, K', T, fun i => ?_, ?_, fun x => ?_, h0, hK⟩
    · rw [corePair_eq false (hU i), P.framing_eq, hf, e.apply_symm_apply]
    · have hb : Function.Bijective π := by
        refine ⟨fun i j h => ?_, fun j => ?_⟩
        · exact Fin.succ_injective _ (e.symm.injective (by rw [← hπ, ← hπ, h]))
        · obtain ⟨i, hi⟩ := Fin.exists_succ_eq.2 (show e j.castSucc ≠ 0 from fun h =>
            Fin.castSucc_ne_last j (e.injective (h.trans he.symm)))
          exact ⟨i, Fin.castSucc_injective _ (by rw [hπ, hi, e.symm_apply_apply])⟩
      exact hP.isSurgeryMap.of_equiv (U.sublink (Fin.succEmb l)) (Equiv.ofBijective π hb)
        fun i x => (hU i.succ x).trans (by rw [← hπ]; rfl)
    · rw [hP.tube_eq, hU, ← he, e.symm_apply_apply]

end Published2.Links.DehnSurgery
