/-
The operators of the official Sobolev spaces as operators between Banach spaces.
-/
import Canon.InstantonFloer.Orientation.SobolevSections
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Realisation

/-!
# Closures of elliptic operators on sections over the cylinder

An elliptic operator between Banach spaces of sections over `ℝ × S³`, in which the smooth sections
with compact support are dense, is the closure of its restriction to these sections.  So it realises
the operator of `SingularInstanton.SobolevData.extend`.

## Main definitions and results

* `SingularInstanton.SobolevData.SquareSpace`: a normed space of square integrable sections.
* `SingularInstanton.SobolevData.IsClosure`: an elliptic operator that extends one on smooth
  sections.
* `SingularInstanton.SobolevData.IsClosure.isImage_iff`: it is the closure.
* `SingularInstanton.SobolevData.IsClosure.realises`,
  `SingularInstanton.SobolevData.exists_realisation`: it realises the operator on sections.
-/

open Set Filter Topology MeasureTheory
open FloerAnalysis.Orientation (Realisation)
open scoped Quaternion

noncomputable section

namespace SingularInstanton.SobolevData

variable {S : SobolevData} {ε : ℝ}

/-- The square integrable sections for the pointwise norm `N` and the weight `ε` form the normed
space `Y`. -/
structure SquareSpace (S : SobolevData) (N : PairPath → ℝ → ℍ[ℝ] → ℝ) (ε : ℝ) (Y : Type*)
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- The square integrable sections. -/
  space : Submodule ℝ SectionClass
  coe_space : (space : Set SectionClass) = S.squareIntegrable N ε
  /-- The element of `Y` given by a section. -/
  equiv : space ≃ₗ[ℝ] Y
  normSq_eq (u : space) : S.normSq N ε u = ENNReal.ofReal (‖equiv u‖ ^ 2)

variable {E Y Z : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The element `y` is given by the section `u`. -/
def SquareSpace.Is {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (A : S.SquareSpace N ε Y) (u : SectionClass)
    (y : Y) : Prop :=
  (A.equiv.symm y : SectionClass) = u

namespace SquareSpace

variable {N : PairPath → ℝ → ℍ[ℝ] → ℝ} (A : S.SquareSpace N ε Y) {u : SectionClass} {y : Y}

/-- Every element is given by a section. -/
theorem is_symm (y : Y) : A.Is (A.equiv.symm y) y := rfl

/-- The sections of the space are the square integrable ones. -/
theorem mem_space_iff : u ∈ A.space ↔ u ∈ S.squareIntegrable N ε := Set.ext_iff.1 A.coe_space u

/-- A square integrable section gives an element. -/
theorem is_equiv (u : A.space) : A.Is u (A.equiv u) :=
  congrArg Subtype.val (A.equiv.symm_apply_apply u)

variable {A}

/-- A section that gives an element is square integrable. -/
theorem Is.mem (h : A.Is u y) : u ∈ A.space := h ▸ (A.equiv.symm y).2

/-- The element given by a section. -/
theorem Is.eq (h : A.Is u y) {y' : Y} (h' : A.Is u y') : y = y' :=
  A.equiv.symm.injective (Subtype.ext (Eq.trans h h'.symm))

/-- Convergence of sections in the square norm is convergence of the elements. -/
theorem tendsto_iff {v : ℕ → SectionClass} {z : ℕ → Y} (hv : ∀ n, A.Is (v n) (z n))
    (h : A.Is u y) :
    Tendsto (fun n => S.normSq N ε (v n - u)) atTop (𝓝 0) ↔ Tendsto z atTop (𝓝 y) := by
  have e : ∀ n, S.normSq N ε (v n - u) = ENNReal.ofReal (‖z n - y‖ ^ 2) := fun n => by
    have := A.normSq_eq (A.equiv.symm (z n - y))
    rw [LinearEquiv.apply_symm_apply, map_sub, Submodule.coe_sub] at this
    rwa [show (A.equiv.symm (z n) : SectionClass) = v n from hv n,
      show (A.equiv.symm y : SectionClass) = u from h] at this
  simp only [e]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have h' := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h).sqrt
    simpa [Function.comp_def, Real.sqrt_sq] using h'
  · simpa using ENNReal.tendsto_ofReal (h.pow 2)

end SquareSpace

variable (A : S.SquareSpace S.norm ε Y) (B : S.SquareSpace S.valueNorm ε Z) (i : E →L[ℝ] Y)

/-- The operator `L` between Banach spaces extends the operator `D` on the smooth sections with
compact support, and it is elliptic. -/
structure IsClosure (D : PairPath → PairPath) (L : E →L[ℝ] Z) : Prop where
  injective : Function.Injective i
  exists_norm_le : ∃ C : ℝ, ∀ x, ‖x‖ ≤ C * (‖i x‖ + ‖L x‖)
  exists_test {φ : PairPath} : φ ∈ S.testSections →
    ∃ x, A.Is (toClass φ) (i x) ∧ B.Is (toClass (D φ)) (L x)
  dense : Dense {x | ∃ φ ∈ S.testSections, A.Is (toClass φ) (i x)}

/-- The sections in the Banach space `E`. -/
def unknowns : Submodule ℝ SectionClass :=
  (LinearMap.range (A.equiv.symm.toLinearMap ∘ₗ i.toLinearMap)).map A.space.subtype

variable {A B i}

/-- A section is one of `E` when it gives the image of an element. -/
theorem mem_unknowns_iff {u : SectionClass} : u ∈ unknowns A i ↔ ∃ x, A.Is u (i x) := by
  simp [unknowns, SquareSpace.Is]

variable [CompleteSpace E] {D : PairPath → PairPath} {L : E →L[ℝ] Z}

/-- **The closure of an elliptic operator** is the operator on the Sobolev space. -/
theorem IsClosure.isImage_iff (h : IsClosure A B i D L) {u w : SectionClass} :
    S.IsImage D ε u w ↔ ∃ x, A.Is u (i x) ∧ B.Is w (L x) := by
  constructor
  · rintro ⟨hu, hw, φ, hφ, h₁, h₂⟩
    obtain ⟨y, hy⟩ : ∃ y, A.Is u y := ⟨_, A.is_equiv ⟨u, A.mem_space_iff.2 hu⟩⟩
    obtain ⟨z, hz⟩ : ∃ z, B.Is w z := ⟨_, B.is_equiv ⟨w, B.mem_space_iff.2 hw⟩⟩
    choose x hx hx' using fun n => h.exists_test (hφ n)
    rw [SquareSpace.tendsto_iff hx hy] at h₁
    rw [SquareSpace.tendsto_iff hx' hz] at h₂
    obtain ⟨C, hC⟩ := h.exists_norm_le
    have hc : CauchySeq x := by
      have hyz := ((cauchySeq_iff_tendsto_dist_atTop_0.1 h₁.cauchySeq).add
        (cauchySeq_iff_tendsto_dist_atTop_0.1 h₂.cauchySeq)).const_mul C
      rw [add_zero, mul_zero] at hyz
      refine cauchySeq_iff_tendsto_dist_atTop_0.2
        (squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hyz)
      simpa only [dist_eq_norm, map_sub] using hC (x n.1 - x n.2)
    obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x₀, ?_, ?_⟩
    · rwa [tendsto_nhds_unique ((i.continuous.tendsto x₀).comp hx₀) h₁]
    · rwa [tendsto_nhds_unique ((L.continuous.tendsto x₀).comp hx₀) h₂]
  · rintro ⟨x, hu, hw⟩
    obtain ⟨y, hy, hyx⟩ := mem_closure_iff_seq_limit.1 (h.dense x)
    choose φ hφ hφy using hy
    refine ⟨A.mem_space_iff.1 hu.mem, B.mem_space_iff.1 hw.mem, φ, hφ,
      (SquareSpace.tendsto_iff hφy hu).2 ((i.continuous.tendsto x).comp hyx),
      (SquareSpace.tendsto_iff (fun n => ?_) hw).2 ((L.continuous.tendsto x).comp hyx)⟩
    obtain ⟨x', h₁, h₂⟩ := h.exists_test (hφ n)
    obtain rfl := h.injective (h₁.eq (hφy n))
    exact h₂

/-- The domain of the closure is the Sobolev space. -/
theorem IsClosure.domain_eq (h : IsClosure A B i D L) : S.domain D ε = unknowns A i := by
  ext u
  simp only [domain, mem_ofPred_eq, h.isImage_iff, SetLike.mem_coe, mem_unknowns_iff]
  exact ⟨fun ⟨_, x, hx, _⟩ => ⟨x, hx⟩, fun ⟨x, hx⟩ => ⟨_, x, hx, B.is_symm (L x)⟩⟩

/-- The values of the closure. -/
theorem IsClosure.extend_eq (h : IsClosure A B i D L) {x : E} {u : SectionClass}
    (hu : A.Is u (i x)) : B.Is (S.extend D ε u) (L x) := by
  have hw {w} : S.IsImage D ε u w ↔ B.Is w (L x) := h.isImage_iff.trans
    ⟨fun ⟨x', h₁, h₂⟩ => h.injective (h₁.eq hu) ▸ h₂, fun h₂ => ⟨x, hu, h₂⟩⟩
  have hex : ∃! w, S.IsImage D ε u w :=
    ⟨_, hw.2 (B.is_symm (L x)), fun w' h' => (hw.1 h').symm⟩
  rw [extend, dif_pos hex]
  exact hw.1 hex.choose_spec.1

/-- An elliptic operator is realised in any realisation of the sections which is isomorphic to its
Banach spaces. -/
theorem IsClosure.realises (h : IsClosure A B i D L) {E' Z' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] {U₀ T₀ : Submodule ℝ SectionClass}
    {Q₀ : Set (SectionClass → ℝ)} {R : Realisation U₀ T₀ Q₀ E' Z'} {a : E ≃L[ℝ] E'} {b : Z ≃L[ℝ] Z'}
    {L' : E' →L[ℝ] Z'} (hs : Function.Surjective R.emb)
    (hA : ∀ {u x}, A.Is u (i x) ↔ ∃ hu, R.emb ⟨u, hu⟩ = a x)
    (hB : ∀ {w z}, B.Is w z ↔ ∃ hw, R.tgt ⟨w, hw⟩ = b z) (hL : ∀ x, b (L x) = L' (a x)) :
    S.domain D ε = U₀ ∧ R.Realises (S.extend D ε) L' := by
  let x : U₀ →ₗ[ℝ] E := a.symm.toLinearMap ∘ₗ R.emb
  have hx (u : U₀) : a (x u) = R.emb u := a.apply_symm_apply _
  have h1 (u : U₀) : A.Is u (i (x u)) := hA.2 ⟨u.2, (hx u).symm⟩
  have h2 (u : U₀) : B.Is (S.extend D ε u) (L (x u)) := h.extend_eq (h1 u)
  have h3 (u : U₀) := hB.1 (h2 u)
  have h4 (u : U₀) : S.extend D ε u = B.equiv.symm (L (x u)) := (h2 u).symm
  refine ⟨h.domain_eq.trans (congrArg _ (Submodule.ext fun u => mem_unknowns_iff.trans
    ⟨fun ⟨_, hJ⟩ => (hA.1 hJ).fst, fun hu => ⟨_, h1 ⟨u, hu⟩⟩⟩)), ⟨⟨fun u v => ?_, fun c u => ?_⟩,
      fun u => (h3 u).fst, fun u => ?_, fun w _ _ => hs w⟩⟩
  · exact (h4 (u + v)).trans (by simp [h4])
  · exact (h4 (c • u)).trans (by simp [h4])
  · rw [(h3 u).snd, hL, hx]

/-- **Elliptic operators are realised** by operators on the Sobolev space. -/
theorem exists_realisation (hi : Function.Injective i)
    (hq : ∀ q ∈ S.forms, ∃ l : Y →L[ℝ] ℝ, ∀ u : A.space, q u = l (A.equiv u))
    (hs : ∀ u ∈ A.space, (∀ q ∈ S.forms, q u = 0) → u = 0) :
    ∃ R : Realisation (unknowns A i) B.space S.forms E Z, Function.Surjective R.emb ∧
      (∀ u : unknowns A i, A.Is u (i (R.emb u))) ∧ (∀ f : B.space, B.Is f (R.tgt f)) ∧
        ∀ {D : PairPath → PairPath} {L : E →L[ℝ] Z}, IsClosure A B i D L →
          R.Realises (S.extend D ε) L := by
  let f : E →ₗ[ℝ] SectionClass := A.space.subtype ∘ₗ A.equiv.symm.toLinearMap ∘ₗ i.toLinearMap
  have hf : Function.Injective f :=
    A.space.injective_subtype.comp (A.equiv.symm.injective.comp hi)
  have hr : LinearMap.range f = unknowns A i := LinearMap.range_comp _ _
  let emb : unknowns A i ≃ₗ[ℝ] E :=
    (LinearEquiv.ofEq _ _ hr).symm ≪≫ₗ (LinearEquiv.ofInjective f hf).symm
  have hemb (u : unknowns A i) : A.Is u (i (emb u)) :=
    congrArg Subtype.val ((LinearEquiv.ofInjective f hf).apply_symm_apply
      ((LinearEquiv.ofEq _ _ hr).symm u))
  refine ⟨⟨emb.toLinearMap, B.equiv.toLinearMap, emb.injective, B.equiv.injective,
    B.equiv.surjective.denseRange, fun q h => ?_, fun u h => Subtype.ext (hs u (hemb u).mem h)⟩,
    emb.surjective, hemb, B.is_equiv, fun {D L} h => ?_⟩
  · obtain ⟨l, hl⟩ := hq q h
    refine ⟨l.comp i, fun u => (hl ⟨u, (hemb u).mem⟩).trans (congrArg l ?_)⟩
    exact (A.is_equiv _).eq (hemb u)
  · have he (u : unknowns A i) : B.Is (S.extend D ε u) (L (emb u)) := h.extend_eq (hemb u)
    have he' (u : unknowns A i) : S.extend D ε u = B.equiv.symm (L (emb u)) := (he u).symm
    exact ⟨⟨fun u v => (he' (u + v)).trans (by simp [he']),
      fun c u => (he' (c • u)).trans (by simp [he'])⟩, fun u => (he u).mem,
      fun u => (he u).eq (B.is_equiv ⟨_, (he u).mem⟩),
      fun w _ _ => ⟨emb.symm w, emb.apply_symm_apply w⟩⟩

end SingularInstanton.SobolevData

end
