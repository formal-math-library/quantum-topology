import Canon.Bridge.Proofs.Manifold3.Ohtsuki.AsTransfer
import Canon.Kirby.Admissible
import Canon.Lemmas.DehnSurgery.PairPresentation
import Canon.Lemmas.Kirby.TubeTrace
import Canon.Lemmas.Manifold3.LinkingClassSymm

/-!
# Unit-framed links and admissible framed links

A framed link given by tubes `τ i : S¹ × ℂ → M` is, read on `ℝ × ℂ`, a link with a tube `T` around
it.  It is unit-framed in the sense of `Canon.IsUnitFramed` exactly when `T` is in the sense of
`Knot.Tube.HasUnitFraming`.

`Canon.IsUnitFramedSplitLink` is the condition, for any oriented 3-manifold, that the link is
unit-framed and each of its components is null-homologous in the complement of every other one.  In
an integral homology sphere the second part is `Manifold3.IsAlgebraicallySplit`.  In the 3-sphere
the condition is `DehnSurgery.IsAdmissible`, for framed links whose framings are recorded as
integers.

## Main results

* `Published3.Links.isUnitFramed_iff_exists_hasUnitFraming`: the two notions of unit-framed links.
* `Published3.Links.isUnitFramedSplitLink_iff_exists`: the unit-framed links whose components are
  null-homologous in the complements of each other, in every oriented 3-manifold.
* `Published3.Links.isUnitFramedSplitLink_iff_exists_isAlgebraicallySplit`: the two notions of
  algebraically split links with framings `±1`, in an integral homology sphere.
* `Published3.Links.isUnitFramedSplitLink_iff_exists_isAdmissible`: the same in the 3-sphere.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links

section UnitFramed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {n : ℕ} {o : Manifold.Orientation (𝓡 3) M}

/-- The tubes `T i` of a link in an oriented 3-manifold, read on `S¹ × ℂ`, are unit-framed exactly
when the link framed by `T` is. -/
theorem isUnitFramed_circleTube_iff {L : Knot.Link (𝓡 3) M n} (T : Knot.Tube L)
    (hT : T.PreservesOrientation o) :
    Canon.IsUnitFramed o.toOther T.circleTube ↔ T.HasUnitFraming := by
  refine ⟨fun h => ?_, fun ⟨ε, h⟩ i =>
    ⟨ε i, (T.hasFraming_iff_isSeifertFramedTube hT i _).1 (h i)⟩⟩
  choose ε h using h
  exact ⟨ε, fun i => (T.hasFraming_iff_isSeifertFramedTube hT i _).2 (h i)⟩

/-- **Unit-framed links agree.**  The maps `τ i` of `S¹ × ℂ` in an oriented 3-manifold are the tubes
of a unit-framed link exactly when they are, read on the circle, an orientation preserving tube of
a link for which the link is unit-framed. -/
theorem isUnitFramed_iff_exists_hasUnitFraming [T2Space M] (τ : Fin n → Circle × ℂ → M) :
    (Canon.IsFramedLinkTubes o.toOther τ ∧ Canon.IsUnitFramed o.toOther τ) ↔
      ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L),
        T.PreservesOrientation o ∧ T.circleTube = τ ∧ T.HasUnitFraming := by
  constructor
  · rintro ⟨h, hu⟩
    obtain ⟨L, T, hT, -, rfl⟩ := h.exists_tube
    exact ⟨L, T, hT, rfl, (isUnitFramed_circleTube_iff T hT).1 hu⟩
  · rintro ⟨L, T, hT, rfl, hu⟩
    exact ⟨T.isFramedLinkTubes_circleTube hT, (isUnitFramed_circleTube_iff T hT).2 hu⟩

/-- In every oriented 3-manifold, the maps `τ i` of `S¹ × ℂ` are the tubes of a link as in
`Canon.IsUnitFramedSplitLink` exactly when they are, read on the circle, an orientation preserving
tube of a link that is unit-framed and has every component null-homologous in the complement of
every other one. -/
theorem isUnitFramedSplitLink_iff_exists [T2Space M] (τ : Fin n → Circle × ℂ → M) :
    Canon.IsUnitFramedSplitLink o.toOther τ ↔
      ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L),
        T.PreservesOrientation o ∧ T.circleTube = τ ∧ T.HasUnitFraming ∧
          ∀ (i j : Fin n) (h : i ≠ j), Manifold3.linkingHomology L h = 1 := by
  constructor
  · intro h
    obtain ⟨L, T, hT, -, rfl⟩ := h.1.exists_tube
    have hs := (T.isUnitFramedSplitLink_circleTube_iff hT).1 h
    exact ⟨L, T, hT, rfl, hs.2, hs.1⟩
  · rintro ⟨L, T, hT, rfl, hu, hs⟩
    exact (T.isUnitFramedSplitLink_circleTube_iff hT).2 ⟨hs, hu⟩

/-- **Algebraically split links with framings `±1` in an integral homology sphere agree.**  The maps
`τ i` of `S¹ × ℂ` are the tubes of such a link exactly when they are, read on the circle, an
orientation preserving tube of an algebraically split link that is unit-framed. -/
theorem isUnitFramedSplitLink_iff_exists_isAlgebraicallySplit [T2Space M]
    (hM : Manifold3.IsIntegralHomologySphere (𝓡 3) M) (τ : Fin n → Circle × ℂ → M) :
    Canon.IsUnitFramedSplitLink o.toOther τ ↔
      ∃ (L : Knot.Link (𝓡 3) M n) (T : Knot.Tube L),
        T.PreservesOrientation o ∧ T.circleTube = τ ∧ T.HasUnitFraming ∧
          Manifold3.IsAlgebraicallySplit L := by
  simp only [isUnitFramedSplitLink_iff_exists, Manifold3.IsAlgebraicallySplit, hM, true_and]

end UnitFramed

section Sphere

variable {n : ℕ}

/-- For a tube of a framed link of the 3-sphere whose parallels have the framings as linking numbers
with their components, the tubes on `S¹ × ℂ` form an algebraically split link with framings `±1`
exactly when the framed link is admissible. -/
theorem isUnitFramedSplitLink_circleTube_iff_isAdmissible
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
    (T : Knot.Tube L.toLink) (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hf : ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) :
    Canon.IsUnitFramedSplitLink (Manifold.sphereOrientation 3).toOther T.circleTube ↔
      DehnSurgery.IsAdmissible L := by
  rw [T.isUnitFramedSplitLink_circleTube_iff hT, DehnSurgery.IsAdmissible]
  refine and_congr (forall₃_congr fun i j h =>
    Manifold3.linkingHomology_eq_one_iff_sphereLinkingNumber h) ?_
  have key : ∀ i (k : ℤ), T.HasFraming i k ↔ L.framing i = k := fun i k => by
    rw [T.hasFraming_iff_corePair hT, hf]
  constructor
  · rintro ⟨ε, h⟩ i
    rw [(key i _).1 (h i)]
    exact (Int.units_eq_one_or (ε i)).imp (congrArg Units.val) (congrArg Units.val)
  · intro h
    have h' : ∀ i, ∃ ε : ℤˣ, L.framing i = ε := fun i =>
      (h i).elim (fun e => ⟨1, e⟩) fun e => ⟨-1, e⟩
    choose ε hε using h'
    exact ⟨ε, fun i => (key i _).2 (hε i)⟩

/-- **Algebraically split links with framings `±1` in the 3-sphere agree.**  The maps `τ i` of
`S¹ × ℂ` in the 3-sphere are the tubes of such a link exactly when they are, read on the circle, an
orientation preserving tube of an admissible framed link, each parallel having the framing as
linking number with its component. -/
theorem isUnitFramedSplitLink_iff_exists_isAdmissible
    (τ : Fin n → Circle × ℂ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    Canon.IsUnitFramedSplitLink (Manifold.sphereOrientation 3).toOther τ ↔
      ∃ (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (T : Knot.Tube L.toLink), T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
          T.circleTube = τ ∧ (∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i) ∧
            DehnSurgery.IsAdmissible L := by
  constructor
  · intro h
    obtain ⟨L, T, hT, -, rfl⟩ := h.1.exists_tube
    exact ⟨⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩, T, hT, rfl, fun _ => rfl,
      (isUnitFramedSplitLink_circleTube_iff_isAdmissible
        ⟨L, fun i => (T.corePair i).sphereLinkingNumber 0 1⟩ T hT fun _ => rfl).1 h⟩
  · rintro ⟨L, T, hT, rfl, hf, h⟩
    exact (isUnitFramedSplitLink_circleTube_iff_isAdmissible L T hT hf).2 h

/-- Every framed link of the 3-sphere has a tube as in the comparison. -/
theorem exists_tube_framing
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    ∃ T : Knot.Tube L.toLink, T.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      ∀ i, (T.corePair i).sphereLinkingNumber 0 1 = L.framing i :=
  Knot.Tube.exists_preservesOrientation_sphereLinkingNumber_eq L.toLink L.framing

end Sphere

end Published3.Links

end
