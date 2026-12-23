import Canon.Lemmas.KhovanovRozansky.ShiftZero

/-!
# Composites of maps that are the identity outside a disc

Maps linear over the outside compose to maps linear over the outside, and a null homotopic map
composed on either side with a morphism of complexes inside the disc is null homotopic.  The outside
of the composite may be any matching whose pairs pass through the middle diagram.

## Main results

* `KhovanovRozansky.DiscMatching.isOutsideLinear_comp`: composites of maps linear over the outside.
* `KhovanovRozansky.DiscMatching.isNullHomotopic_comp_isInsideMap`,
  `KhovanovRozansky.DiscMatching.isNullHomotopic_isInsideMap_comp`: composites with null homotopic
  maps.
-/

noncomputable section

open MatrixFactorization

namespace KhovanovRozansky.DiscMatching

variable {n : ℕ}

/-- The parity and the height of a basis element under a renaming of its kind. -/
theorem genParity_cast {k k' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (a : FactorGen n k) :
    LinkMarking.genParity n k' (e ▸ a) = LinkMarking.genParity n k a ∧
      LinkMarking.genHeight n k' (e ▸ a) = LinkMarking.genHeight n k a := by
  subst e
  exact ⟨rfl, rfl⟩

/-- Renamings of kinds compose. -/
theorem genCast_trans {k k' k'' : Bool ⊕ (Unit ⊕ Unit)} (e : k = k') (e' : k' = k'')
    (e'' : k = k'') (a : FactorGen n k) : (e' ▸ e ▸ a : FactorGen n k'') = e'' ▸ a := by
  subst e; subst e'
  rfl

/-- A sign is `1` or `-1`. -/
theorem paritySign_eq_one_or (a : ZMod 2) : paritySign a = 1 ∨ paritySign a = -1 := by
  revert a; decide

/-- Signs of sums of parities. -/
theorem paritySign_add (a b : ZMod 2) : paritySign (a + b) = paritySign a * paritySign b := by
  revert a b; decide

variable {X Y Z : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} {m' : LinkMarking Y}
  {m'' : LinkMarking Z} {P : m.Position ≃. m'.Position} {M : m.MarkVar ≃. m'.MarkVar}
  {P' : m'.Position ≃. m''.Position} {M' : m'.MarkVar ≃. m''.MarkVar}
  {P'' : m.Position ≃. m''.Position} {M'' : m.MarkVar ≃. m''.MarkVar}

/-- Minus a map linear over the outside is one. -/
theorem isOutsideLinear_neg {p : ZMod 2} {h : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h f) :
    IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h (-f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, hf.1 x x' hx v, smul_neg]
  · rw [LinearMap.neg_apply, LinearMap.neg_apply, hf.2 r r' hr e a b v, map_neg, smul_neg]

/-- A sum of maps linear over the outside is one. -/
theorem isOutsideLinear_add {p : ZMod 2} {h : ℤ} {f g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h f)
    (hg : IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h g) :
    IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h (f + g) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.add_apply, LinearMap.add_apply, hf.1 x x' hx v, hg.1 x x' hx v, smul_add]
  · rw [LinearMap.add_apply, LinearMap.add_apply, hf.2 r r' hr e a b v, hg.2 r r' hr e a b v,
      map_add, smul_add]

/-- An integer multiple of a map linear over the outside is one. -/
theorem isOutsideLinear_zsmul {p : ZMod 2} {h : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (z : ℤ)
    (hf : IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h f) :
    IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h (z • f) := by
  refine ⟨fun x x' hx v => ?_, fun r r' hr e a b v => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.1 x x' hx v, smul_comm]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hf.2 r r' hr e a b v, map_zsmul, smul_comm]

/-- Pairs of the composite outside pass through the middle. -/
def PassesThrough (P : m.Position ≃. m'.Position) (M : m.MarkVar ≃. m'.MarkVar)
    (P' : m'.Position ≃. m''.Position) (M' : m'.MarkVar ≃. m''.MarkVar)
    (P'' : m.Position ≃. m''.Position) (M'' : m.MarkVar ≃. m''.MarkVar) : Prop :=
  (∀ x x'', x'' ∈ M'' x → ∃ x', x' ∈ M x ∧ x'' ∈ M' x') ∧
    ∀ r r'', r'' ∈ P'' r → ∃ r', r' ∈ P r ∧ r'' ∈ P' r' ∧ m.kind r = m'.kind r'

/-- A composite of maps linear over the outside is one. -/
theorem isOutsideLinear_comp (hT : PassesThrough P M P' M' P'' M'') {p p' : ZMod 2} {h h' : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : IsOutsideLinear (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h f)
    (hg : IsOutsideLinear (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' h' g) :
    IsOutsideLinear (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') (h + h') (g ∘ₗ f) := by
  refine ⟨fun x x'' hx v => ?_, fun r r'' hr e a b v => ?_⟩
  · obtain ⟨x', hx', hx''⟩ := hT.1 x x'' hx
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.1 x x' hx' v, hg.1 x' x'' hx'']
  · obtain ⟨r', hr', hr'', he⟩ := hT.2 r r'' hr
    have he' : m'.kind r' = m''.kind r'' := he.symm.trans e
    have hcast : ∀ c : FactorGen n (m.kind r), (he' ▸ (he ▸ c) : FactorGen n (m''.kind r'')) =
        e ▸ c := fun c => genCast_trans he he' e c
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hf.2 r r' hr' he a b v, map_zsmul,
      hg.2 r' r'' hr'' he', smul_smul, hcast, hcast]
    congr 1
    simp only [(genParity_cast he _).1, (genParity_cast he _).2]
    rw [add_mul p, paritySign_add, add_mul h, Int.negOnePow_add, Units.val_mul]
    ring

/-- A composite of homogeneous maps is homogeneous. -/
theorem isHomogeneous_comp {p p' : ZMod 2} {h h' q q' : ℤ}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q f)
    (hg : IsHomogeneous (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' h' q' g) :
    IsHomogeneous (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') (h + h') (q + q') (g ∘ₗ f) := by
  intro ε i j v hv
  have := hg _ _ _ _ (hf ε i j v hv)
  rw [← add_assoc, ← add_assoc, ← add_assoc]
  exact this

/-- Minus a homogeneous map is homogeneous. -/
theorem isHomogeneous_neg {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q f) :
    IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q (-f) := by
  intro ε i j v hv γ a ha
  refine hf ε i j v hv γ a ?_
  change a ∈ (-(f v γ)).support at ha
  rwa [MvPolynomial.support_neg] at ha

/-- A sum of homogeneous maps is homogeneous. -/
theorem isHomogeneous_add {p : ZMod 2} {h q : ℤ} {f g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q f)
    (hg : IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q g) :
    IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q (f + g) := by
  classical
  intro ε i j v hv γ a ha
  change a ∈ (f v γ + g v γ).support at ha
  rcases Finset.mem_union.1 (MvPolynomial.support_add ha) with ha | ha
  · exact hf ε i j v hv γ a ha
  · exact hg ε i j v hv γ a ha

/-- An integer multiple of a homogeneous map is homogeneous. -/
theorem isHomogeneous_zsmul {p : ZMod 2} {h q : ℤ} {f : m.Chain n →ₗ[ℚ] m'.Chain n} (z : ℤ)
    (hf : IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q f) :
    IsHomogeneous (X := X) (Y := Y) ⟨m, m', P, M⟩ n p h q (z • f) := by
  intro ε i j v hv γ a ha
  refine hf ε i j v hv γ a ?_
  change a ∈ (z • f v γ).support at ha
  exact MvPolynomial.support_smul ha

/-- A sum of null homotopic maps is null homotopic. -/
theorem isNullHomotopic_add {p : ZMod 2} {f g : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f)
    (hg : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p g) :
    IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (f + g) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  obtain ⟨η', K', g₁, g₂, g₃, g₄, g₅, g₆⟩ := hg
  refine ⟨η + η', K + K', isOutsideLinear_add h₁ g₁, isHomogeneous_add h₂ g₂, fun v => ?_,
    isOutsideLinear_add h₄ g₄, isHomogeneous_add h₅ g₅, fun v => ?_⟩
  · simp only [LinearMap.add_apply, map_add, h₃, g₃, smul_add]
  · simp only [LinearMap.add_apply, map_add, h₆, g₆, smul_add]
    abel

/-- Minus a null homotopic map is null homotopic. -/
theorem isNullHomotopic_neg {p : ZMod 2} {f : m.Chain n →ₗ[ℚ] m'.Chain n}
    (hf : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f) :
    IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p (-f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  refine ⟨-η, -K, isOutsideLinear_neg h₁, isHomogeneous_neg h₂, fun v => ?_,
    isOutsideLinear_neg h₄, isHomogeneous_neg h₅, fun v => ?_⟩
  · simp only [LinearMap.neg_apply, map_neg, h₃, smul_neg]
  · simp only [LinearMap.neg_apply, map_neg, h₆, smul_neg]
    abel

/-- A null homotopic map after a morphism of complexes is null homotopic. -/
theorem isNullHomotopic_comp_isInsideMap (hT : PassesThrough P M P' M' P'' M'') {p p' : ZMod 2}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : IsInsideMap (X := X) (Y := Y) ⟨m, m', P, M⟩ n p 0 0 f)
    (hg : IsNullHomotopic (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' g) :
    IsNullHomotopic (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') (g ∘ₗ f) := by
  obtain ⟨f₁, f₂, f₃, J, J₁, J₂, J₃⟩ := isInsideMap_zero_iff.1 hf
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hg
  refine ⟨η ∘ₗ f, K ∘ₗ f + paritySign p' • (η ∘ₗ J), ?_, ?_, fun v => ?_, ?_, ?_, fun v => ?_⟩
  · simpa only [zero_add] using isOutsideLinear_comp hT f₁ h₁
  · simpa only [zero_add] using isHomogeneous_comp (P'' := P'') (M'' := M'') f₂ h₂
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, h₃, f₃, map_zsmul, smul_smul,
      paritySign_add, mul_comm]
  · refine isOutsideLinear_add ?_ (isOutsideLinear_zsmul _ ?_)
    · simpa only [zero_add, add_assoc] using isOutsideLinear_comp hT f₁ h₄
    · have := isOutsideLinear_congr (h' := 0) ⟨1, by ring⟩ (isOutsideLinear_comp hT J₁ h₁)
      rwa [show p + 1 + p' = p + p' + 1 by ring] at this
  · refine isHomogeneous_add ?_ (isHomogeneous_zsmul _ ?_)
    · simpa only [zero_add, add_assoc] using isHomogeneous_comp (P'' := P'') (M'' := M'') f₂ h₅
    · simpa only [show p + 1 + p' = p + p' + 1 by ring, show (1 : ℤ) + -1 = 0 from rfl,
        add_zero, zero_sub] using isHomogeneous_comp (P'' := P'') (M'' := M'') J₂ h₂
  · have hJ := J₃ v
    rw [sub_eq_iff_eq_add] at hJ
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, h₆ (f v), hJ,
      f₃ v, map_add, map_zsmul, h₃, smul_add, smul_smul, paritySign_add]
    rcases paritySign_eq_one_or p with hs | hs <;> rcases paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, mul_one, mul_neg, neg_neg] <;> abel

/-- A morphism of complexes after a null homotopic map is null homotopic. -/
theorem isNullHomotopic_isInsideMap_comp (hT : PassesThrough P M P' M' P'' M'') {p p' : ZMod 2}
    {f : m.Chain n →ₗ[ℚ] m'.Chain n} {g : m'.Chain n →ₗ[ℚ] m''.Chain n}
    (hf : IsNullHomotopic (X := X) (Y := Y) ⟨m, m', P, M⟩ n p f)
    (hg : IsInsideMap (X := Y) (Y := Z) ⟨m', m'', P', M'⟩ n p' 0 0 g) :
    IsNullHomotopic (X := X) (Y := Z) ⟨m, m'', P'', M''⟩ n (p + p') (g ∘ₗ f) := by
  obtain ⟨η, K, h₁, h₂, h₃, h₄, h₅, h₆⟩ := hf
  obtain ⟨g₁, g₂, g₃, J, J₁, J₂, J₃⟩ := isInsideMap_zero_iff.1 hg
  refine ⟨g ∘ₗ η, paritySign p' • (g ∘ₗ K) + -(J ∘ₗ η), ?_, ?_, fun v => ?_, ?_, ?_, fun v => ?_⟩
  · simpa only [add_zero] using isOutsideLinear_comp hT h₁ g₁
  · simpa only [add_zero] using isHomogeneous_comp (P'' := P'') (M'' := M'') h₂ g₂
  · rw [LinearMap.comp_apply, LinearMap.comp_apply, g₃, h₃, map_zsmul, smul_smul,
      paritySign_add, mul_comm]
  · refine isOutsideLinear_add (isOutsideLinear_zsmul _ ?_) (isOutsideLinear_neg ?_)
    · have := isOutsideLinear_comp hT h₄ g₁
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero] at this
    · have := isOutsideLinear_congr (h' := 0) ⟨1, by ring⟩ (isOutsideLinear_comp hT h₁ J₁)
      rwa [← add_assoc] at this
  · refine isHomogeneous_add (isHomogeneous_zsmul _ ?_) (isHomogeneous_neg ?_)
    · have := isHomogeneous_comp (P'' := P'') (M'' := M'') h₅ g₂
      rwa [show p + 1 + p' = p + p' + 1 by ring, add_zero, add_zero] at this
    · have := isHomogeneous_comp (P'' := P'') (M'' := M'') h₂ J₂
      rwa [← add_assoc, zero_sub, show (-1 : ℤ) + 1 = 0 from rfl, zero_add] at this
  · have hJ := J₃ (η v)
    rw [sub_eq_iff_eq_add, eq_comm, ← eq_sub_iff_add_eq'] at hJ
    have hd : g (m'.factorDifferential n (K v)) =
        paritySign p' • m''.factorDifferential n (g (K v)) := by
      rw [g₃, smul_smul]
      rcases paritySign_eq_one_or p' with hs | hs <;> simp [hs]
    simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply, h₆ v,
      map_add,
      map_zsmul, map_neg, hJ, hd, h₃, smul_add, smul_smul, paritySign_add]
    rcases paritySign_eq_one_or p with hs | hs <;> rcases paritySign_eq_one_or p' with hs' | hs' <;>
      simp only [hs, hs', one_smul, neg_smul, mul_one, mul_neg, neg_neg] <;> abel

end KhovanovRozansky.DiscMatching
