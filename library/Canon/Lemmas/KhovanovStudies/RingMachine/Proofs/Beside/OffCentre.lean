/-
Over a commutative ring: the sides of a straight split diagram.
-/
import Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.OffCentre
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Reading.StandardCarry
import Canon.Lemmas.KhovanovStudies.RingMachine.Theory.Reading.ShellSphere

/-!
# Over a commutative ring: the sides of a straight split diagram

The statements of
`Canon.Lemmas.FurtherProofs.LasagnaAlgebra.Proofs.OffCentre`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, unchanged.

## Main definitions and results

* `exists_sideDiagram`: **The diagram of one side** of a straight split diagram: it has the ball
  and the oriented surface of that side and, for theories in which radial diagrams do, the
  identity as its value.
-/

open scoped Manifold ContDiff RealInnerProductSpace
open Set Metric Function Lasagna Lasagna.GlTwo FloerLinks
open scoped Pointwise

noncomputable section

open FurtherProofs.LasagnaAlgebra

namespace KhovanovStudies.RingMachine

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere. -/
private abbrev S3 : Type := sphere (0 : E4) 1

variable {L : Bool → SphereLink} {T : SphereLink}

/-- **The diagram of one side** of a straight split diagram: it has the ball and the oriented
surface of that side and, for theories in which radial diagrams do, the identity as its value. -/
theorem exists_sideDiagram (E : Lasagna.Diagram L T)
    (hball : ∀ b, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      (E.ball b).toFun p = splitCentre b + (1 / 4 : ℝ) • p)
    (hside : ∀ b, ∀ p ∈ (L b).carrier, InSplitHemisphere b p)
    (hcar : E.surface.carrier = {x | ∃ b, ∃ p ∈ (L b).carrier,
      x ∈ segment ℝ (splitCentre b + (1 / 4 : ℝ) • (p : EuclideanSpace ℝ (Fin 4)))
        (p : EuclideanSpace ℝ (Fin 4))}) (b : Bool) :
    ∃ D : Lasagna.Diagram (fun _ : Unit => L b) (L b), D.ball () = E.ball b ∧
      D.surface.carrier = {x ∈ E.surface.carrier | InSplitHemisphere b x} ∧
      D.surface.frames = {q ∈ E.surface.frames | InSplitHemisphere b q.1.proj} ∧
      ∀ {k : Type} [CommRing k] {A : SpaceTheory k} (B : SphereTheory A)
        (Bp : BallProduct A),
        (∀ {K : SphereLink} (R : Lasagna.Diagram (fun _ : Unit => K) K), R.IsRadial →
          ∀ (h : ℤ) (x : B.space (mirrorRound K) h),
            standardValue R B Bp (Fintype.sum_unique fun _ : Unit => h)
              (fun _ => x) = x) →
        ∀ (h : ℤ) (x : B.space (mirrorRound (L b)) h),
          standardValue D B Bp (Fintype.sum_unique fun _ : Unit => h)
            (fun _ => x) = x := by
  choose R D f hR hDb hDc hf using fun i : Bool =>
    exists_pushedDiagram (L i) (norm_splitCentre i).le (E.ball i) (hball i)
  have hpos : ∀ i, ∀ x ∈ (D i).surface.carrier, InSplitHemisphere i x := fun i x hx => by
    rw [hDc] at hx
    obtain ⟨p, hp, hx⟩ := hx
    refine (convex_halfSpace_gt (innerₛₗ ℝ (splitCentre i)).isLinear 0).segment_subset ?_ ?_ hx
    · exact inSplitHemisphere_add_smul (hside i p hp) (by norm_num)
    · exact hside i p hp
  obtain ⟨U, hUc, -, hUf, -⟩ := Surface.exists_union (D true).surface (D false).surface
    (disjoint_left.2 fun x h1 h2 =>
      Bool.noConfusion (eq_of_inSplitHemisphere (hpos _ x h1) (hpos _ x h2)))
  have hmem : ∀ x, x ∈ U.carrier ↔ ∃ i, x ∈ (D i).surface.carrier := fun x => by
    rw [hUc, mem_union, Bool.exists_bool]
    exact or_comm
  have hEc : U.carrier = E.surface.carrier := Set.ext fun x => by
    rw [hmem, hcar]
    simp only [hDc, mem_ofPred_eq]
  have hU : U.frames = E.surface.frames := by
    refine Surface.frames_eq_of_side hEc fun x hx => ?_
    obtain ⟨i, hxi⟩ := (hmem x).1 hx
    rw [hDc] at hxi
    obtain ⟨p, hp, hxp⟩ := hxi
    obtain ⟨v, hv, rfl⟩ := id hp
    obtain ⟨a, ha, hq⟩ := ((D i).crosses' ()).2.1 v hv
    obtain ⟨a', ha', hq'⟩ := (E.crosses' i).2.1 v hv
    rw [hDb] at hq
    refine ⟨segment ℝ _ _, fun y hy => (hmem y).2 ⟨i, by rw [hDc]; exact ⟨v.proj, hp, hy⟩⟩,
      (convex_segment _ _).isPreconnected, hxp,
      (⟨(E.ball i).toFun (v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (E.ball i).toFun (v.proj : E4) a⟩,
        tangentMap (𝓡 3) (𝓡 4) (E.ball i).sphereMap v), ?_, _, hq', rfl, ?_,
      innerₛₗ ℝ (v.proj : E4), ?_, ?_, ?_⟩
    · rw [hUf]
      cases i
      exacts [.inr hq, .inl hq]
    · show (E.ball i).toFun (v.proj : E4) ∈ _
      rw [hball i _ (sphere_subset_closedBall v.proj.2)]
      exact left_mem_segment ℝ _ _
    · show ⟪(v.proj : E4), (tangentMap (𝓡 3) (𝓡 4) (E.ball i).sphereMap v).2⟫ = 0
      rw [tangentMap_sphereMap_affine _ (hball i), real_inner_smul_right, inner_sphereVec,
        mul_zero]
    all_goals
      show 0 < ⟪(v.proj : E4), mfderiv (𝓡 4) (𝓡 4) (E.ball i).toFun (v.proj : E4) _⟫
      rw [mfderiv_toFun_affine _ (hball i), real_inner_smul_right, real_inner_comm]
      positivity
  refine ⟨D b, hDb b, ?_, ?_, fun {k} _ {A} B Bp hrad h x => ?_⟩
  · ext x
    rw [mem_sep_iff, ← hEc, hmem]
    exact ⟨fun hx => ⟨⟨b, hx⟩, hpos b x hx⟩,
      fun ⟨⟨i, hi⟩, hb⟩ => eq_of_inSplitHemisphere (hpos i x hi) hb ▸ hi⟩
  · ext q
    rw [mem_sep_iff, ← hU, hUf]
    have hs : ∀ i, q ∈ (D i).surface.frames → InSplitHemisphere i q.1.proj := fun i hq =>
      hpos i _ ((D i).surface.proj_mem_carrier_of_mem_frames hq).1
    constructor
    · intro hq
      refine ⟨?_, hs b hq⟩
      cases b
      exacts [.inr hq, .inl hq]
    · rintro ⟨hq | hq, hb⟩ <;> obtain rfl := eq_of_inSplitHemisphere (hs _ hq) hb <;> exact hq
  · have hr : RoundLink.IsImage (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
        (mirrorRound (L b)) (mirrorRound (L b)) :=
      RoundLink.isImage_refl (fun y => by rw [mirrorConj_refl]; rfl) _
    have ht : B.transport (mirrorConj (Diffeomorph.refl (𝓡 3) S3 ∞))
        (preserves_mirrorConj (Manifold.Orientation.preserves_diffeomorph_refl _)) _ _ hr h x
          = x := by
      simp only [mirrorConj_refl]
      exact B.transport_refl' _ _ _ _ _
    have key := standardValue_carries B Bp (hf b) (fun _ => hr) hr
      (h' := fun _ => h) (Fintype.sum_unique fun _ : Unit => h)
      (Fintype.sum_unique fun _ : Unit => h) (fun _ => x) (fun _ => x) fun _ => ht.symm
    rw [key, hrad (R b) (hR b) h x, ht]
    simp [koszulSign_refl]

end KhovanovStudies.RingMachine

end
