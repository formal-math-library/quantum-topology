/-
Standard values of radial diagrams.
-/
import Canon.Lemmas.Lasagna.GlTwo.Reading.ShellSphere
import Canon.Lemmas.Lasagna.GlTwo.Reading.StandardCarry
import Canon.Lemmas.Lasagna.GlTwo.Reading.TurnedDiagram
import Canon.Lemmas.Lasagna.DiffeoIsotopy.Rotation
import Canon.Lemmas.Lasagna.Transport.MappedLink

/-!
# Radial diagrams give the identity

A radial diagram over a link that misses the pole is a shell over the cylinder of the link in
space.  A rotation takes a radial diagram over any link to one over a link that misses the pole, so
by naturality the standard value of every radial diagram is the identity once shells have the
values of their readings.

## Main results

* `Lasagna.GlTwo.exists_isSkyImage`, `Lasagna.GlTwo.isShellOver_cylinder`: the shell.
* `Lasagna.GlTwo.exists_carries_radial`: the rotation.
* `Lasagna.GlTwo.standardValue_radial`: the value.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Lasagna.GlTwo

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The reflection fixes the pole. -/
theorem mirrorSphere_spherePole : mirrorSphere Knot.spherePole = Knot.spherePole := by
  refine Subtype.ext ?_
  rw [coe_mirrorSphere, mirrorIsometry_apply, spherePole_eq_pole]
  ext i
  fin_cases i <;> simp [Pole.pole]

/-- **A link that misses the pole runs along the image of a link of space.** -/
theorem exists_isSkyImage {K : SphereLink} (hK : Pole.pole ∉ K.carrier) :
    ∃ L : SpaceLink, IsSkyImage K L ∧ K.carrier = skyPoint '' L.2.carrier := by
  set R := (exists_parametrisation K).choose
  have hR : R.tangents = K.tangents := (exists_parametrisation K).choose_spec
  have hcar : K.carrier = R.2.carrier := by
    rw [OrientedFramedLink.carrier, ← hR, RoundLink.proj_image_tangents]
  obtain ⟨N, hN⟩ := exists_toSphere_eq (R.2.mapDiffeo mirrorSphere) fun i t e => hK (by
    rw [Knot.Link.mapDiffeo_apply] at e
    have e' := congrArg mirrorSphere e
    rw [mirrorSphere_mirrorSphere, mirrorSphere_spherePole, spherePole_eq_pole] at e'
    rw [hcar, ← e']
    exact mem_iUnion.2 ⟨i, t, rfl⟩)
  have hpt : ∀ i u, skyPoint (N i u) = R.2 i u := fun i u => by
    rw [skyPoint_eq, ← Knot.Link.toSphere_apply, hN, Knot.Link.mapDiffeo_apply,
      mirrorSphere_mirrorSphere]
  refine ⟨⟨R.1, N⟩, fun i s => ⟨1, one_pos, ?_⟩, ?_⟩
  · rw [← hR]
    refine ⟨i, s, 1, one_pos, ?_⟩
    have key : ∀ γ δ : ℝ → S3, γ = δ →
        (⟨γ s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ s (1 : ℝ)⟩ : TangentBundle (𝓡 3) S3) =
          ⟨δ s, (1 : ℝ) • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) δ s (1 : ℝ)⟩ := by
      rintro γ _ rfl
      rfl
    exact key _ _ (funext (hpt i))
  · rw [hcar]
    ext x
    constructor
    · intro hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
      exact ⟨N i t, mem_iUnion.2 ⟨i, t, rfl⟩, hpt i t⟩
    · rintro ⟨_, hy, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
      exact mem_iUnion.2 ⟨i, t, (hpt i t).symm⟩

/-- **A radial diagram is a shell over the cylinder** of a link of space under its link. -/
theorem isShellOver_cylinder {K : SphereLink} {D : Lasagna.Diagram (fun _ : Unit => K) K} {r : ℝ}
    (h0 : 0 < r) (h1 : r < 1) (hb : ∀ q ∈ closedBall (0 : E4) 1, (D.ball ()).toFun q = r • q)
    (hc : D.surface.carrier = K.cone r) {L : SpaceLink}
    (hcar : K.carrier = skyPoint '' L.2.carrier) :
    IsShellOver (L := L) (M := L) D r (Knot.LinkCobordism.cylinder L.2) := by
  refine ⟨h0, h1, hb, hc.trans ?_⟩
  ext x
  constructor
  · rintro ⟨p, hp, t, ht, rfl⟩
    obtain ⟨y, hy, rfl⟩ := hcar ▸ hp
    have hr : (0 : ℝ) < 1 - r := sub_pos.2 h1
    refine ⟨(y, (t - r) / (1 - r)), ⟨hy, div_nonneg (sub_nonneg.2 ht.1) hr.le,
      (div_le_one hr).2 (by linarith [ht.2])⟩, ?_⟩
    have e : (1 - (t - r) / (1 - r)) * r + (t - r) / (1 - r) = t := by
      field_simp
      ring
    simp only [e]
  · rintro ⟨⟨y, u⟩, ⟨hy, hu0, hu1⟩, rfl⟩
    exact ⟨skyPoint y, hcar ▸ mem_image_of_mem _ hy, (1 - u) * r + u,
      ⟨by nlinarith, by nlinarith⟩, rfl⟩

/-- **A rotation that takes a point to the pole carries a radial diagram** to a radial diagram
over the image link. -/
theorem exists_carries_radial {K : SphereLink} {D : Lasagna.Diagram (fun _ : Unit => K) K}
    (hD : D.IsRadial) (q : S3) :
    ∃ (K' : SphereLink) (D' : Lasagna.Diagram (fun _ : Unit => K') K')
      (f : E4 ≃ₘ^∞⟮𝓡 4, 𝓡 4⟯ E4), D'.IsRadial ∧ K.IsMappedTo (Pole.sphereTurn q) K' ∧
      Carries f (Equiv.refl Unit) (fun _ => Pole.sphereTurn q) (Pole.sphereTurn q) D D' := by
  obtain ⟨K', hK⟩ := K.exists_isMappedTo (Pole.sphereTurn q)
  have hg : ∀ p : S3, Pole.turn q (p : E4) = Pole.sphereTurn q p := fun _ => rfl
  obtain ⟨D', hb, hc, hn, hC⟩ := exists_turned (R := Pole.turn q)
    ((Pole.det_turn q).symm ▸ one_pos) hg (Pole.preserves_sphereTurn q) D
    (L' := fun _ : Unit => K') (fun _ => hK) hK
  exact ⟨K', D', _, isRadial_turned hg hK hb hc hn hD, hK, hC⟩

variable {k : Type} [Field k] {A : SpaceTheory k} (B : SphereTheory A) (Bp : BallProduct A)

/-- **The standard value of a radial diagram is the identity**, if shells have the values of their
readings for standard values. -/
theorem standardValue_radial (hA : A.SignBlind)
    (hshell : ∀ {K T : SphereLink} {E : Lasagna.Diagram (fun _ : Unit => K) T} {r : ℝ}
      {L M : SpaceLink} {S : Knot.LinkCobordism L.2 M.2} (hE : IsShellOver E r S)
      {d : Unit → ℤ} {m : ℤ} (e : ∑ i, d i = m),
        (hE.reading ℝ).sphereValue B Bp (0 : ℝ) e = standardValue E B Bp e)
    {K : SphereLink} (D : Lasagna.Diagram (fun _ : Unit => K) K) (hD : D.IsRadial) (h : ℤ)
    (x : B.space (mirrorRound K) h) :
    standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) = x := by
  obtain ⟨q, hq, -⟩ := exists_notMem_carrier_of_finite K finite_empty
  obtain ⟨K', D', f, hD', hK, hf⟩ := exists_carries_radial hD q
  set i := isImage_mirrorRound hK
  set τ := B.transport (mirrorConj (Pole.sphereTurn q))
    (preserves_mirrorConj (Pole.preserves_sphereTurn q)) _ _ i h
  have key := standardValue_carries B Bp hf (fun _ => i) i
    (h' := fun _ => h) (Fintype.sum_unique _) (Fintype.sum_unique _) (fun _ => x) (fun _ => τ x)
    fun _ => rfl
  simp only [koszulSign_refl, Units.val_one, one_smul] at key
  refine τ.injective (key.symm.trans ?_)
  have hpole : Pole.pole ∉ K'.carrier := fun hm => by
    rw [OrientedFramedLink.carrier_eq_image hK] at hm
    obtain ⟨y, hy, e⟩ := hm
    exact hq (((Pole.sphereTurn q).injective (e.trans (Pole.sphereTurn_self q).symm)) ▸ hy)
  have hrad := hD'
  obtain ⟨r, h0, h1, hb, hc, -⟩ := hrad
  obtain ⟨L, hL, hcar⟩ := exists_isSkyImage hpole
  have hE := isShellOver_cylinder h0 h1 hb hc hcar
  obtain ⟨s, -, hs, hval⟩ := hE.exists_sphereValue_eq (P := ℝ) hL hL B Bp hA
  rw [← hshell hE, hval, hs fun _ _ => Iff.rfl, one_smul, SpaceTheory.castDeg_rfl,
    A.map_cylinder']
  simp

end Lasagna.GlTwo

end
