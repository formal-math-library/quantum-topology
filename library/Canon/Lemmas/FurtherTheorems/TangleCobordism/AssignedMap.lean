import Canon.Lemmas.KhovanovRozansky.InsideEquivalence
import Canon.Lemmas.FurtherTheorems.TangleCobordism.InsideMap

/-!
# Isomorphisms inside a disc, for a tangle and for its closure

A morphism inside a disc of a marked tangle diagram, a homotopy of that form and an isomorphism in
the homotopy category of that form give those of the closed diagram, and conversely.

## Main results

* `FurtherTheorems.TangleCobordism.MatchesInside.isInsideMap_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isInsideMap_of_extends`: morphisms.
* `FurtherTheorems.TangleCobordism.MatchesInside.isInsideIso_inside`,
  `FurtherTheorems.TangleCobordism.MatchesInside.isLocalEquivalence_of_extends`: isomorphisms.
-/

noncomputable section

open MatrixFactorization KhovanovRozansky LinkMarking MvPolynomial FurtherTheorems.TangleMovie

namespace FurtherTheorems.TangleCobordism

variable {a b n : ℕ} {ε : Fin a ⊕ Fin b → Bool} {X X' : Σ P : Diagram.PD, P.Orientation}
  {D₀ D₁ D₁' : MarkedCode ε} {m : LinkMarking X} {m' : LinkMarking X'}
  {c : ClosureDatum D₀ D₁ m} {c' : ClosureDatum D₀ D₁' m'} {R : D₁.Mark → D₁'.Mark → Prop}
  {S : D₁.Position → D₁'.Position → Prop} {P : m.Position ≃. m'.Position}
  {τ : m.MarkVar ≃. m'.MarkVar}

namespace MatchesInside

/-- The part of a morphism inside the disc is one of the tangle. -/
theorem isInsideMap_inside (h : MatchesInside c c' R (AreOutside R) P τ) {e p : ZMod 2} {q : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : DiscMatching.IsInsideMap ⟨m, m', P, τ⟩ n e 0 q f)
    (he : e = p + D₁.code.numCrossings + D₁'.code.numCrossings) (γ : MirrorIndex n D₀) :
    TangleMovie.IsInsideMap R n p q (c.inside c' γ f) := by
  subst he
  obtain ⟨h₁, K, h₂, h₃, h₄, h₅, h₆⟩ := hf
  refine ⟨h.isOutsideLinear_inside h₁ γ, ClosureDatum.isHomogeneous_inside h₃ γ,
    ClosureDatum.factorDifferential_inside_of_forall (h.keepsOutside h₁) γ h₅,
    c.inside c' γ K, h.isOutsideLinear_inside h₂ γ, ClosureDatum.isHomogeneous_inside h₄ γ, ?_⟩
  have e := ClosureDatum.edgeDifferential_inside_of_forall (h.keepsOutside h₁) γ
    (h.keepsOutside h₂) h₆
  simpa using e

/-- The extension of a morphism inside the disc is one of the closures. -/
theorem isInsideMap_of_extends (h : MatchesInside c c' R (AreOutside R) P τ) {e p : ZMod 2} {q : ℤ}
    {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hg : TangleMovie.IsInsideMap R n p q g)
    (he : e = p + D₁.code.numCrossings + D₁'.code.numCrossings) :
    DiscMatching.IsInsideMap ⟨m, m', P, τ⟩ n e 0 q f := by
  subst he
  obtain ⟨h₁, h₂, h₃, k, h₄, h₅, h₆⟩ := hg
  obtain ⟨K, hK⟩ := c.exists_extends c' k fun p => h₄.1 _ _ (h.boundaryMark p)
  have hg := map_gradingChain h₂
  have hk := map_gradingChain h₅
  refine ⟨h.isOutsideLinear_of_extends hf h₁.1 h₁.2 (mod_cast hg), K,
    h.isOutsideLinear_of_extends hK h₄.1 h₄.2 (mod_cast hk), hf.hasTridegree h₂, hK.hasTridegree h₅,
    hf.factorDifferential_of_forall hg h₃, ?_⟩
  exact hf.edgeDifferential_of_forall (i := 0) hg hK (mod_cast hk) (by simpa using h₆)

/-- The part of a null homotopic map is null homotopic. -/
theorem isNullHomotopic_inside (h : MatchesInside c c' R S P τ) {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : DiscMatching.IsNullHomotopic ⟨m, m', P, τ⟩ n 0 f) (γ : MirrorIndex n D₀) :
    TangleMovie.IsNullHomotopic R S n (c.inside c' γ f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  have h₀ : paritySign 0 = 1 := rfl
  simp only [h₀, one_smul] at h₃ h₆
  refine ⟨c.inside c' γ η, c.inside c' γ K, h.isOutsideLinear_inside h₁ γ,
    ClosureDatum.isHomogeneous_inside h₂ γ, fun v => ?_, h.isOutsideLinear_inside h₄ γ,
    ClosureDatum.isHomogeneous_inside h₅ γ,
    ClosureDatum.inside_eq_of_forall (h.keepsOutside h₁) γ (h.keepsOutside h₄) h₆⟩
  have e := ClosureDatum.factorDifferential_inside_of_forall (h.keepsOutside h₁) γ (s := 1)
    (by simpa using h₃) v
  rwa [one_smul] at e

/-- The extension of a null homotopic map is null homotopic. -/
theorem isNullHomotopic_of_extends (h : MatchesInside c c' R S P τ)
    {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hg : TangleMovie.IsNullHomotopic R S n g) :
    DiscMatching.IsNullHomotopic ⟨m, m', P, τ⟩ n 0 f := by
  obtain ⟨η, k, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  obtain ⟨H, hH⟩ := c.exists_extends c' η fun p => h₁.1 _ _ (h.boundaryMark p)
  obtain ⟨K, hK⟩ := c.exists_extends c' k fun p => h₄.1 _ _ (h.boundaryMark p)
  have hη := map_gradingChain h₂
  have hk := map_gradingChain h₅
  have h₀ : paritySign 0 = 1 := rfl
  have e : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  rw [e] at hη
  rw [Int.cast_zero] at hk
  refine ⟨H, K, h.isOutsideLinear_of_extends hH h₁.1 h₁.2 (mod_cast hη), hH.hasTridegree h₂,
    hH.factorDifferential_of_forall (p := 0) (i := 1) (mod_cast hη)
      (by simpa [h₀, one_smul] using h₃),
    h.isOutsideLinear_of_extends hK h₄.1 h₄.2 (mod_cast hk), hK.hasTridegree h₅, ?_⟩
  simp only [h₀, one_smul]
  exact hf.eq_of_forall hH hη hK hk h₆

/-- The part of the difference of a map and the identity. -/
theorem inside_sub_id (γ : MirrorIndex n D₀) (f : m.Chain n →ₗ[ℚ] m.Chain n) :
    c.inside c γ (f - LinearMap.id) = c.inside c γ f - LinearMap.id :=
  LinearMap.ext fun v => by
    rw [ClosureDatum.inside_apply, LinearMap.sub_apply, map_sub, LinearMap.sub_apply,
      ClosureDatum.inside_apply, LinearMap.id_apply, LinearMap.id_apply,
      ClosureDatum.part_glue_one]

/-- The extension of the difference of a map and the identity. -/
theorem extends_sub_id {g : D₁.Chain n →ₗ[ℚ] D₁.Chain n} {f : m.Chain n →ₗ[ℚ] m.Chain n}
    (h : c.Extends c g f) : c.Extends c (g - LinearMap.id) (f - LinearMap.id) := fun γ q v => by
  rw [LinearMap.sub_apply, LinearMap.sub_apply, map_sub, h, LinearMap.id_apply, LinearMap.id_apply]

/-- Factors outside, read backwards. -/
theorem areOutside_flip : AreOutside (flip R) = flip (AreOutside R) :=
  funext fun _ => funext fun _ => propext
    ⟨fun h => ⟨fun e => h.1 (List.forall₂_nil_right_iff.1 (e ▸ h.2)), h.2.flip⟩,
      fun h => ⟨fun e => h.1 (List.forall₂_nil_right_iff.1 (e ▸ h.2)), h.2.flip⟩⟩

/-- The part of an isomorphism inside the disc is one of the tangle. -/
theorem isInsideIso_inside (h : MatchesInside c c' R (AreOutside R) P τ) {e : ZMod 2}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : DiscMatching.IsLocalEquivalence ⟨m, m', P, τ⟩ n e f)
    (he : e = D₁.code.numCrossings + D₁'.code.numCrossings) (γ : MirrorIndex n D₀) :
    IsInsideIso R n (c.inside c' γ f) := by
  obtain ⟨h₁, g, h₂, h₃, h₄⟩ := hf
  have h' : MatchesInside c' c (flip R) (AreOutside (flip R)) P.symm τ.symm :=
    areOutside_flip ▸ h.symm
  change m'.Chain n →ₗ[ℚ] m.Chain n at g
  refine ⟨h.isInsideMap_inside h₁ (by rw [he, zero_add]) γ, c'.inside c γ g,
    h'.isInsideMap_inside h₂ (by rw [he, zero_add, add_comm]) γ, ?_, ?_⟩
  · have e : c.inside c γ (g ∘ₗ f - LinearMap.id) =
        c'.inside c γ g ∘ₗ c.inside c' γ f - LinearMap.id := by
      rw [inside_sub_id, (h'.keepsOutside h₂.1).inside_comp γ f]
    exact e ▸ h.source.isNullHomotopic_inside h₃ γ
  · have e : c'.inside c' γ (f ∘ₗ g - LinearMap.id) =
        c.inside c' γ f ∘ₗ c'.inside c γ g - LinearMap.id := by
      rw [inside_sub_id, (h.keepsOutside h₁.1).inside_comp γ g]
    exact e ▸ h.symm.source.isNullHomotopic_inside h₄ γ

/-- The extension of an isomorphism inside the disc is one of the closures. -/
theorem isLocalEquivalence_of_extends (h : MatchesInside c c' R (AreOutside R) P τ) {e : ZMod 2}
    {g : D₁.Chain n →ₗ[ℚ] D₁'.Chain n} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (hf : c.Extends c' g f)
    (hg : IsInsideIso R n g) (he : e = D₁.code.numCrossings + D₁'.code.numCrossings) :
    DiscMatching.IsLocalEquivalence ⟨m, m', P, τ⟩ n e f := by
  obtain ⟨h₁, k, h₂, h₃, h₄⟩ := hg
  have h' : MatchesInside c' c (flip R) (AreOutside (flip R)) P.symm τ.symm :=
    areOutside_flip ▸ h.symm
  obtain ⟨K, hK⟩ := c'.exists_extends c k fun p => h₂.1.1 _ _ (h'.boundaryMark p)
  exact ⟨h.isInsideMap_of_extends hf h₁ (by rw [he, zero_add]), K,
    h'.isInsideMap_of_extends hK h₂ (by rw [he, zero_add, add_comm]),
    h.source.isNullHomotopic_of_extends (extends_sub_id (hK.comp hf)) h₃,
    h.symm.source.isNullHomotopic_of_extends (extends_sub_id (hf.comp hK)) h₄⟩

end MatchesInside

end FurtherTheorems.TangleCobordism
