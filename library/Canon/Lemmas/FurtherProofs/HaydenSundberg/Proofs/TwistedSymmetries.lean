/-
Knots twisted many times along the rings of a hyperbolic link have only inner symmetries.
-/
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.KnotSymmetry
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.LongFillings
import Canon.Lemmas.FurtherProofs.HaydenSundberg.Proofs.TwistedVolume

/-!
# Symmetries of knots with many twists

A knot with four rings whose complement is hyperbolic and has the pattern of
`FurtherProofs.HaydenSundberg.Pattern` is twisted along the rings.  When the numbers of turns are
large and differ enough, the twisted knot is hyperbolic and every diffeomorphism of the 3-sphere
that carries it to itself induces the identity of its group, up to the choice of a path.

## Main results

* `FurtherProofs.HaydenSundberg.eventually_isRealizedBy_id`: the twisted knots.
-/

open Filter Hyperbolic Set
open Canon (SphereThree)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.HaydenSundberg

variable {κ : Fin 4 → ℂ × ℝ → SphereThree} {K : Knot.Link (𝓡 3) SphereThree 1} {T : Knot.Tube K}
  {s : ℝ}

/-- **Knots with many turns have only inner symmetries.**  Let a knot and four rings form a
hyperbolic link with the pattern of `Pattern`.  Twist the knot along the rings, with numbers of
turns that tend to infinity at different rates, except that those of the first two rings have a
constant sum.  For all large indices the twisted knot is hyperbolic, and every diffeomorphism of the
3-sphere that carries it to itself induces the identity of its group, up to the choice of a path. -/
theorem eventually_isRealizedBy_id (h : IsTwistTubes κ (T.circleTube 0) s)
    (hK : Disjoint K.carrier (twistCircles κ)) (hF : (ringLink h.isTwistSites hK).IsHyperbolic)
    (hP : ∀ [ChartedSpace (EuclideanHalfSpace 3) (twistExterior κ (T.circleTube 0) s)]
      [IsManifold (𝓡∂ 3) ∞ (twistExterior κ (T.circleTube 0) s)]
      (B : Manifold3.BoundaryTori (twistExterior κ (T.circleTube 0) s) 5), B.torus = h.torus →
      ∀ S : CompleteStructure ((𝓡∂ 3).interior (twistExterior κ (T.circleTube 0) s)),
        ∃ P : Pattern S.Γ, (∀ i, S.Represents Subtype.val (B.curve i 1 0) (P.m i)) ∧
          ∀ i, S.Represents Subtype.val (B.curve i 0 1) (P.l i))
    {t : ℕ → Fin 4 → ℤ} {g : ℤ} (ht : ∀ i, Tendsto (fun n => |t n i|) atTop atTop)
    (hg : ∀ n, t n 0 + t n 1 = g)
    (hne : ∀ i j, i ≠ j → ¬(i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 0) →
      Tendsto (fun n => |(|t n i| - |t n j|)|) atTop atTop) :
    ∀ᶠ n in atTop, (twistedLink h.isTwistSites hK (t n)).IsHyperbolic ∧
      ∀ f : SphereThree ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ SphereThree,
        f '' (twistedLink h.isTwistSites hK (t n)).carrier =
          (twistedLink h.isTwistSites hK (t n)).carrier →
        ∀ f₀ : C((twistedLink h.isTwistSites hK (t n)).complement,
            (twistedLink h.isTwistSites hK (t n)).complement), (∀ x, (f₀ x : SphereThree) = f x) →
          ∀ x, FundamentalGroup.IsRealizedBy (MonoidHom.id (FundamentalGroup
            (twistedLink h.isTwistSites hK (t n)).complement x)) f₀ := by
  obtain ⟨_, _, B, hor, hB⟩ := h.exists_boundaryTori hK
  have := h.compactSpace_twistExterior
  obtain ⟨S₀, -, hS₀⟩ := hF
  obtain ⟨e⟩ := h.nonempty_homeomorph_interior hK
  let S := S₀.transport e.symm
  have hvol : S.volume < ⊤ := hS₀
  obtain ⟨P, hm, hl⟩ := hP B hB S
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1
    (eventually_isHyperbolic_twistedLink h.isTwistSites hK S₀ hS₀ ht one_pos)
  choose S' hS' hfin using fun n => (hn₀ (n₀ + n) (Nat.le_add_right n₀ n)).1
  let φ := fun n =>
    (h.nonempty_homeomorph_compl_boundary_twistedExterior hK (t (n₀ + n))).some
  -- the homomorphisms
  choose F π hF hπ using fun n => exists_lift_hom S (S' n)
    ((h.exteriorTwist hK (t (n₀ + n))).comp ⟨Subtype.val, continuous_subtype_val⟩)
  have hadd : Tendsto (fun n => n₀ + n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n n₀) tendsto_id
  have key := P.eventually_mem_of_isDehnFilling B hor hvol hm hl (t := fun n => t (n₀ + n))
    (fun i => (ht i).comp hadd) (fun n => hg _) (fun i j hij hij' => (hne i j hij hij').comp hadd) _
    (fun n => h.isDehnFilling_curve_succ hB (t (n₀ + n))) _ φ S' π
    (fun n => surjective_of_lift (hF n) (hπ n)
      (h.surjective_map_exteriorTwist hK _ (S.proj (UpperHalfSpace.mk 0 1 one_pos))))
    fun n i γ hγ => eq_one_of_represents
      (represents_comp (hF n) (hπ n) (h.exteriorTwist hK _) (fun x => rfl) hγ)
      (h.nullhomotopic_exteriorTwist hK _ i ⟨_, continuous_of_represents hγ⟩ fun u => by
        show B.torus i.succ (u ^ (1 : ℤ), u ^ t (n₀ + n) i) = _
        rw [hB, zpow_one])
  obtain ⟨N, hN⟩ := eventually_atTop.1 key
  refine eventually_atTop.2 ⟨n₀ + N, fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (le_trans (Nat.le_add_right n₀ N) hn)
  exact ⟨⟨S' n, hS' n, hfin n⟩, fun f hf f₀ hf₀ x =>
    isRealizedBy_id_of_isometries (S' n) (hfin n).ne (hN n (by omega)) hf hf₀ x⟩

end FurtherProofs.HaydenSundberg

end
