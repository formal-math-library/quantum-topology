import Canon.Lemmas.Links2.Proofs.Skein.SkeinModule
import Canon.Lemmas.Skein.Bracket.TwistedUnknot
import Canon.Lemmas.Skein.FramingTwist
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Other.Proofs.Lemmas.Skein.GroupSkein.FramingFree
import Canon.Published2.FramingRelation

/-!
# Turns of the framing and the framing relation

The official framing relation is about any function of framed links.  The proofs have a condition on
the classes in the skein module, that one more turn of the framing of a component multiplies them by
a power of `-A³`.  For these classes the two conditions are equivalent.  For other functions the
official relation implies the one on turns, which leaves the exponent open: the constant function `1`
has the exponent zero, and it satisfies the official relation only if `A³ = -1`.

## Main statements

* `Published2.Links.FramingRelation.exists_turn_smul`: every function of the isotopy classes of
  framed links with the official framing relation is multiplied by a power of `-A³` when the framing
  of a component is turned.
* `Published2.Links.FramingRelation.satisfiesFramingRelation_iff_turnScalesClass`: for the classes in
  the skein module the official relation is the condition of the proofs.
* `Published2.Links.FramingRelation.exists_turn_smul_and_not_satisfiesFramingRelation`: for other
  functions the official relation is stronger.
-/

noncomputable section

open Set Skein Skein.OtherBridge Published2.Links.LinkClass
open scoped Manifold ContDiff

namespace Published2.Links.FramingRelation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {o : Manifold.Orientation I M} {A : Rˣ}

omit [FiniteDimensional ℝ E] in
/-- Isotopic framed oriented links have isotopic annuli. -/
theorem germClass_eq_of_isotopic {L L' : OrientedFramedLink I M} (h : L.Isotopic L') :
    germClass (I := I) L.2.1 = germClass L'.2.1 := by
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  | rel L L' h =>
    obtain ⟨F, σ, e, hF, hband, he, h0, h1⟩ := h
    have hF1 := hband 1 (right_mem_Icc.2 zero_le_one)
    rw [← h0, germClass_eq_of_family hF fun u hu => (hband u hu).isBandGerm,
      germClass_eq_of_isBandFamily hF1 ⟨_, _, _, hF1, rfl⟩ rfl]
    refine (germClass_eq_of_isBandFamily L'.2.2 _ (Set.ext fun x => ⟨?_, ?_⟩)).symm
    · rintro ⟨i, s, t, ht, rfl⟩
      exact ⟨σ i, s, e i * t, by rwa [abs_mul, he, one_mul], (h1 i s t).symm⟩
    · rintro ⟨j, s, t, ht, rfl⟩
      obtain ⟨i, rfl⟩ := σ.surjective j
      have he2 : e i * e i = 1 := by rw [← abs_mul_abs_self, he, one_mul]
      exact ⟨i, s, e i * t, by rwa [abs_mul, he, one_mul], by rw [h1, ← mul_assoc, he2, one_mul]⟩

omit [FiniteDimensional ℝ E] in
/-- A function of the isotopy classes of framed links with the official framing relation changes by
a power of `-A³` when the annuli are replaced by other ones with the same cores. -/
theorem exists_smul_germClass (hE : Module.finrank ℝ E = 3) {f : LinkClass I M → V}
    (hf : SatisfiesFramingRelation o A fun K => f (Quotient.mk _ K)) {n : ℕ}
    {b b' : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hcore : ∀ i s, b' i (s, 0) = b i (s, 0)) :
    ∃ k : ℤ, f (germClass b) = (-(A ^ 3)) ^ k • f (germClass b') := by
  have h := OrientedFramedLink.apply_eq_of_core_eq (X := Set V)
    (f := fun L => MulAction.orbit (Subgroup.zpowers (-(A ^ 3) : Rˣ)) (f (germClass L.2.1))) o hE
    (fun L L' h => by rw [germClass_eq_of_isotopic h]) (fun n b k g hb hg h => ?_) hb hb' hcore
  · obtain ⟨⟨g, k, rfl⟩, hg⟩ := MulAction.orbit_eq_iff.1 h
    exact ⟨k, hg.symm⟩
  · obtain ⟨-, -, -, K, K', hK, hK', hKK'⟩ := h
    refine MulAction.orbit_eq_iff.2 ⟨⟨_, Subgroup.mem_zpowers _⟩, ?_⟩
    change -(A ^ 3) • f (germClass b) = f (germClass _)
    rw [germClass_eq_of_isBandFamily hb K hK, germClass_eq_of_isBandFamily hg K' hK']
    refine Eq.trans ?_ (hf K K' hKK').symm
    rw [Units.smul_def, Units.val_neg, Units.val_pow_eq_pow_val, neg_smul]

/-- The same for links in the interior given by curves with vector fields along them: the value
changes by a power of `-A³` when the vector fields are replaced by other ones. -/
theorem exists_smul_linkClass_of_isInteriorPoint (hE : Module.finrank ℝ E = 3)
    {f : LinkClass I M → V} (hf : SatisfiesFramingRelation o A fun K => f (Quotient.mk _ K)) {n : ℕ}
    {β β' : Fin n → ℝ → TangentBundle I M} (hβ : Canon.IsFramedLinkBand β)
    (hβ' : Canon.IsFramedLinkBand β') (hcurve : ∀ i t, (β' i t).proj = (β i t).proj)
    (hint : ∀ i t, I.IsInteriorPoint (β i t).proj) :
    ∃ k : ℤ, f (linkClass ⟨n, β, hβ⟩) = (-(A ^ 3)) ^ k • f (linkClass ⟨n, β', hβ'⟩) := by
  have hi : IsInterior (⟨n, β, hβ⟩ : Canon.FramedLink I M) := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact hint i t
  have hi' : IsInterior (⟨n, β', hβ'⟩ : Canon.FramedLink I M) := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    exact (hcurve i t).symm ▸ hint i t
  obtain ⟨b, hb⟩ := exists_isGermOf hi
  obtain ⟨b', hb'⟩ := exists_isGermOf hi'
  obtain ⟨ε, hε, h⟩ := exists_pos_forall_isBandFamily hb.1
  obtain ⟨ε', hε', h'⟩ := exists_pos_forall_isBandFamily hb'.1
  have hw : 0 < min ε ε' := lt_min hε hε'
  rw [linkClass_eq_germClass hb, linkClass_eq_germClass hb', ← germClass_thinBand hb.1 hw,
    ← germClass_thinBand hb'.1 hw]
  refine exists_smul_germClass hE hf (h _ hw (min_le_left _ _)) (h' _ hw (min_le_right _ _))
    fun i s => ?_
  rw [thinBand_apply, thinBand_apply, mul_zero, hb.core, hb'.core]
  exact hcurve i s

/-- The same for links that may touch the boundary. -/
theorem exists_smul_linkClassEquiv (hE : Module.finrank ℝ E = 3)
    {f : LinkClass I M → V} (hf : SatisfiesFramingRelation o A fun K => f (Quotient.mk _ K)) {n : ℕ}
    {β β' : Fin n → ℝ → TangentBundle I M} (hβ : Canon.IsFramedLinkBand β)
    (hβ' : Canon.IsFramedLinkBand β') (hcurve : ∀ i t, (β' i t).proj = (β i t).proj) :
    ∃ k : ℤ, f (linkClassEquiv o hE (Canon.LinkClass.mk ⟨n, β, hβ⟩)) =
      (-(A ^ 3)) ^ k • f (linkClassEquiv o hE (Canon.LinkClass.mk ⟨n, β', hβ'⟩)) := by
  obtain ⟨g, hg, hint⟩ := Canon.exists_inward_family (I := I)
    (⟨n, β, hβ⟩ : Canon.FramedLink I M).isCompact_image
  have h1 (L : Canon.FramedLink I M) : Canon.LinkClass.mk L =
      Canon.LinkClass.mk (L.map (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)) :=
    Quotient.sound (hg.isIsotopic_map L)
  have h2 (i : Fin n) (t : ℝ) : I.IsInteriorPoint (g 1 (β i t).proj) :=
    hint 1 one_ne_zero _ (Canon.FramedLink.mem_image.2 ⟨i, t, rfl⟩)
  have h3 {γ : Fin n → ℝ → TangentBundle I M} (hγ : Canon.IsFramedLinkBand γ)
      (h : ∀ i t, (γ i t).proj = (β i t).proj) : IsInterior ((⟨n, γ, hγ⟩ : Canon.FramedLink I M).map
        (hg.contMDiff_apply 1) (hg.injective 1) (hg.immersed 1)) := fun x hx => by
    obtain ⟨i, t, rfl⟩ := Canon.FramedLink.mem_image.1 hx
    change I.IsInteriorPoint (g 1 (γ i t).proj)
    exact h i t ▸ h2 i t
  rw [h1, h1 ⟨n, β', hβ'⟩, linkClassEquiv_mk o hE (h3 hβ fun _ _ => rfl),
    linkClassEquiv_mk o hE (h3 hβ' hcurve)]
  exact exists_smul_linkClass_of_isInteriorPoint hE hf _ _
    (fun i t => congrArg (g 1) (hcurve i t)) h2

/-- **Turns of the framing.** Let `f` be a function of the isotopy classes of framed links with the
official framing relation. Then one more turn of the framing of a component multiplies the value of
`f` by a power of `-A³`. -/
theorem exists_turn_smul (hE : Module.finrank ℝ E = 3) {f : LinkClass I M → V}
    (hf : SatisfiesFramingRelation o A fun K => f (Quotient.mk _ K)) (L : Canon.FramedLink I M)
    (i : Fin L.numComponents) {u : ℝ → TangentBundle I M} (hu : Canon.Skein.IsNormalField L i u)
    {θ θ' : ℝ → ℝ} {n : ℤ} (hθ : Canon.Skein.IsAngle θ n) (hθ' : Canon.Skein.IsAngle θ' (n + 1)) :
    ∃ k : ℤ, f (linkClassEquiv o hE (Canon.LinkClass.mk (Canon.Skein.rotatedLink hu hθ))) =
      (-(A ^ 3)) ^ k •
        f (linkClassEquiv o hE (Canon.LinkClass.mk (Canon.Skein.rotatedLink hu hθ'))) := by
  refine exists_smul_linkClassEquiv hE hf _ _ fun j t => ?_
  rcases eq_or_ne j i with rfl | h
  · rw [Function.update_self, Function.update_self]
    rfl
  · rw [Function.update_of_ne h, Function.update_of_ne h]

/-- **The condition on turns of the framing.** The condition of the proofs, that one more turn of
the framing multiplies the class of a link in the skein module by a power of `-A³`, follows from the
official framing relation for this class. -/
theorem turnScalesClass_of_satisfiesFramingRelation [SecondCountableTopology M]
    (hE : Module.finrank ℝ E = 3)
    (h : SatisfiesFramingRelation o A (SkeinModule.mk o R A)) :
    Canon.Skein.TurnScalesClass o.toOther R A := by
  intro L i u hu t₀ _ n
  have hangle (m : ℤ) : Canon.Skein.IsAngle (fun t => m * (2 * Real.pi) * t) m :=
    ⟨by fun_prop, fun t => by ring⟩
  let f (c : LinkClass I M) : SkeinModule o R A :=
    Submodule.Quotient.mk (Finsupp.single c 1)
  have hmk (L : Canon.FramedLink I M) : SkeinModule.moduleEquiv o hE R A
      (Canon.SkeinModule.mk o.toOther R A L) = f (linkClassEquiv o hE (Canon.LinkClass.mk L)) := by
    obtain ⟨K, hK⟩ := Quotient.exists_rep (linkClassEquiv o hE (Canon.LinkClass.mk L))
    rw [SkeinModule.moduleEquiv_mk o hE R A L K hK.symm, ← hK]
    rfl
  obtain ⟨k, hk⟩ := exists_turn_smul (f := f) hE h L i hu (hangle n) (hangle (n + 1))
  refine ⟨_, _, hangle n, hangle (n + 1), k, (SkeinModule.moduleEquiv o hE R A).injective ?_⟩
  rw [map_smul, hmk, hmk, hk, Units.smul_def]

/-- **For the classes in the skein module the official framing relation is the condition of the
proofs.** -/
theorem satisfiesFramingRelation_iff_turnScalesClass [SecondCountableTopology M]
    (hE : Module.finrank ℝ E = 3) :
    SatisfiesFramingRelation o A (SkeinModule.mk o R A) ↔ Canon.Skein.TurnScalesClass o.toOther R A :=
  ⟨turnScalesClass_of_satisfiesFramingRelation hE,
    fun _ _ _ h => SkeinModule.mk_eq_neg_pow_three_smul_of_isFramingTwist o R A h⟩

/-- **For other functions the official relation is stronger**: a function of the isotopy classes of
framed links of `ℝ³` may change by powers of `-A³` under every change of the framing, and not satisfy
the official relation. -/
theorem exists_turn_smul_and_not_satisfiesFramingRelation :
    ∃ f : LinkClass 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) → ℤ,
      (∀ c c', ∃ k : ℤ, f c = (-((1 : ℤˣ) ^ 3)) ^ k • f c') ∧
        ¬SatisfiesFramingRelation (Manifold.Orientation.euclidean 3) (1 : ℤˣ)
          fun K => f (Quotient.mk _ K) := by
  refine ⟨fun _ => 1, fun _ _ => ⟨0, by simp⟩, fun h => ?_⟩
  obtain ⟨L, L', hL, -⟩ := exists_isFramingTwist_bracket_eq
  simpa using h L L' hL

end Published2.Links.FramingRelation
