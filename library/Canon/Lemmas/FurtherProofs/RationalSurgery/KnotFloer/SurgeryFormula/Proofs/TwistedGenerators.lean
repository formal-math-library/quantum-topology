/-
The matching of the generators of the twisted surgery triangle.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.SurgeryLabel
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedCrossings

/-!
# The generators of the twisted system

Off the meridian the waves, the translates and the cores cross the lower circles at the same
parameters, and on the meridian the crossings of the second curve are those of the first and one
for each crossing of the meridian, residue and label, on the same lower circle.  So the generators
of the lower circles with the second family are those with the first and, for each residue and
label, those with the cores.

## Main definitions

* `KnotFloer.SurgeryFormula.IsTwistedSystem.meridianEquiv`: the matching on the meridian.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.generators`: the matching of generators, with the
  labels shifted by a weight.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.torusParam_generators`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function HeegaardFloer Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery
open FloerAnalysis.Degeneration (Gen)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

omit [RiemannSurface S] in
/-- The parameters of the core of the meridian on the lower circles are those of levels. -/
theorem core_mem_lower_iff {w : Circle} {i : Fin (t + 1)} :
    F.core F.μ w ∈ range (F.lower i) ↔ coreLevel F.s₀ w ∈ F.level F.μ i := by
  conv_lhs => rw [← exp_coreLevel F.s₀ w, F.core_exp]
  exact (F.isRadial F.μ).mem_iff i (_, 0) (by simp)

omit [RiemannSurface S] in
/-- Off the meridian the waves, the translates and the cores meet the lower circles at the same
parameters. -/
theorem family_mem_lower_iff {j : Fin (t + 1)} (hj : j ≠ F.μ) (i : Fin (t + 1)) (u : Circle) :
    (shiftedFamily F φ γ j u ∈ range (F.lower i) ↔ F.core j u ∈ range (F.lower i)) ∧
      (fractionalFamily F δ j u ∈ range (F.lower i) ↔ F.core j u ∈ range (F.lower i)) := by
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  rw [shiftedFamily_exp φ γ hj, fractionalFamily_exp δ hj, F.core_exp]
  have h : ∀ θ : ℝ, |θ| < 1 → (F.band j (s, θ) ∈ range (F.lower i) ↔ s ∈ F.level j i) :=
    fun θ hθ => (F.isRadial j).mem_iff i (s, θ) hθ
  rw [h _ (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)),
    h _ ((translateHeight_spec.2.2 s).trans_lt (by norm_num)), h 0 (by simp)]
  exact ⟨Iff.rfl, Iff.rfl⟩

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)
  {P : Type*} {cP : P → Fin (t + 1)} {X : P → ℝ → ℝ}
  (hX : IsGapPlaces T ι F a₀ δ₀ σ η cP X) (hη : b + ε * q ≤ F.s₀ + η / 2)

include D

omit [RiemannSurface S] in
/-- The residues of both curves lie in the gap. -/
theorem residue_near (hη : b + ε * q ≤ F.s₀ + η / 2) {d : ℝ} (hd : d ∈ Icc c 0) (r : Fin q) :
    |b + d - F.s₀ + ε * (r : ℕ)| ≤ η / 2 := by
  have hr : ((r : ℕ) : ℝ) ≤ q := by exact_mod_cast r.2.le
  have h0 : 0 ≤ ε * (r : ℕ) := mul_nonneg D.width_pos.le (Nat.cast_nonneg _)
  have h1 := mul_le_mul_of_nonneg_left hr D.width_pos.le
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [D.radius_lt, D.first.gap.pos, hd.1, hd.2]

include hX hη

/-- The crossings of the first curve by strands and places. -/
def firstCrossings : Crossing F (fun j θ => b + turnLevel q n ε j θ) q P ≃
    {u : Circle // γ u ∈ ⋃ i, range (F.lower i)} :=
  have h := D.first.crossingParam_bijective hX
    (fun r => by simpa using D.residue_near hη (d := 0) ⟨D.neg.le, le_rfl⟩ r)
  Equiv.ofBijective (fun z => ⟨crossingParam F a₀ δ₀ q n ε b
      (fun j θ => b + turnLevel q n ε j θ) X z, (h.2 _).2 (mem_range_self z)⟩)
    ⟨fun _ _ e => h.1 (congrArg Subtype.val e), fun u => by
      obtain ⟨z, hz⟩ := (h.2 u.1).1 u.2
      exact ⟨z, Subtype.ext hz⟩⟩

/-- The crossings of the second curve by strands and places. -/
def secondCrossings : Crossing F (twistLevel q n m a ε (b + c)) q P ≃
    {u : Circle // δ u ∈ ⋃ i, range (F.lower i)} :=
  have h := D.second.crossingParam_bijective hX
    (fun r => D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r)
  Equiv.ofBijective (fun z => ⟨crossingParam F a₀ δ₀ q (n + q * m) ε (b + c)
      (twistLevel q n m a ε (b + c)) X z, (h.2 _).2 (mem_range_self z)⟩)
    ⟨fun _ _ e => h.1 (congrArg Subtype.val e), fun u => by
      obtain ⟨z, hz⟩ := (h.2 u.1).1 u.2
      exact ⟨z, Subtype.ext hz⟩⟩

variable [NeZero m]

/-- **The matching on the meridian.** -/
def meridianEquiv :
    {u : Circle // γ u ∈ ⋃ i, range (F.lower i)} ⊕
        ({w : Circle // F.core F.μ w ∈ ⋃ i, range (F.lower i)} × Fin q) × ZMod m ≃
      {u : Circle // δ u ∈ ⋃ i, range (F.lower i)} :=
  ((Equiv.sumCongr (D.firstCrossings hX hη).symm
      (((Equiv.subtypeEquivRight fun w => by
        simp only [mem_iUnion, core_mem_lower_iff]).prodCongr (Equiv.refl _)).prodCongr
          (Equiv.refl _))).trans
    (Equiv.ofBijective _ D.twistCrossing_bijective)).trans (D.secondCrossings hX hη)

/-- The matching keeps the lower circle of a crossing of the first curve. -/
theorem meridianEquiv_inl_mem (u : {u : Circle // γ u ∈ ⋃ i, range (F.lower i)}) {i : Fin (t + 1)} :
    δ (D.meridianEquiv hX hη (.inl u)).1 ∈ range (F.lower i) ↔ γ u.1 ∈ range (F.lower i) := by
  obtain ⟨z, rfl⟩ := (D.firstCrossings hX hη).surjective u
  have h₁ := D.first.crossingParam_mem hX
    (fun r => by simpa using D.residue_near hη (d := 0) ⟨D.neg.le, le_rfl⟩ r) z
  have h₂ := D.second.crossingParam_mem hX
    (fun r => D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r) (D.twistCrossing (.inl z))
  simp only [meridianEquiv, secondCrossings, firstCrossings, Equiv.trans_apply,
    Equiv.sumCongr_apply, Sum.map_inl, Equiv.symm_apply_apply, Equiv.ofBijective_apply]
  rcases z with z | z
  · exact (h₂.1 i _ rfl).trans (h₁.1 i z rfl).symm
  · have hmem₁ := h₁.2 z rfl
    have hmem₂ := h₂.2 z rfl
    have key : ∀ {y : S}, y ∈ range (F.lower (cP z.1)) →
        (y ∈ range (F.lower i) ↔ cP z.1 = i) := fun {y} hy =>
      ⟨fun h => by
        by_contra hne
        exact disjoint_left.1 (F.lower_disjoint hne) hy h, fun h => h ▸ hy⟩
    exact (key hmem₂).trans (key hmem₁).symm

/-- The matching keeps the lower circle of a crossing of the meridian. -/
theorem meridianEquiv_inr_mem (w : {w : Circle // F.core F.μ w ∈ ⋃ i, range (F.lower i)})
    (k : Fin q) (l : ZMod m) {i : Fin (t + 1)} :
    δ (D.meridianEquiv hX hη (.inr ((w, k), l))).1 ∈ range (F.lower i) ↔
      F.core F.μ w.1 ∈ range (F.lower i) := by
  rw [core_mem_lower_iff]
  exact (D.second.crossingParam_mem hX
    (fun r => D.residue_near hη (d := c) ⟨le_rfl, D.neg.le⟩ r) _).1 i _ rfl

/-- The tuple of the second family of a tuple of the first, or of the cores with a residue and a
label. -/
def twistTuple :
    {τ : Fin (t + 1) → Circle //
        IsCrossingTuple (range ∘ F.lower) (shiftedFamily F φ γ) τ} ⊕
      ({τ : Fin (t + 1) → Circle // IsCrossingTuple (range ∘ F.lower) F.core τ} × Fin q) × ZMod m →
    {τ : Fin (t + 1) → Circle // IsCrossingTuple (range ∘ F.lower) (fractionalFamily F δ) τ}
  | .inl τ => ⟨update τ.1 F.μ (D.meridianEquiv hX hη (.inl ⟨τ.1 F.μ, by
      obtain ⟨p, hp⟩ := τ.2
      exact mem_iUnion.2 ⟨_, by simpa [shiftedFamily_self] using hp F.μ⟩⟩)).1, by
      obtain ⟨p, hp⟩ := τ.2
      refine ⟨p, fun j => ?_⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [update_self, fractionalFamily_self, comp_apply, D.meridianEquiv_inl_mem hX hη]
        simpa [shiftedFamily_self] using hp F.μ
      · rw [update_of_ne hj]
        exact (family_mem_lower_iff (φ := φ) (γ := γ) hj _ _).2.2
          ((family_mem_lower_iff (φ := φ) (γ := γ) (δ := δ) hj _ _).1.1 (hp j))⟩
  | .inr ((ρ, k), l) => ⟨update ρ.1 F.μ (D.meridianEquiv hX hη (.inr ((⟨ρ.1 F.μ, by
      obtain ⟨p, hp⟩ := ρ.2
      exact mem_iUnion.2 ⟨_, hp F.μ⟩⟩, k), l))).1, by
      obtain ⟨p, hp⟩ := ρ.2
      refine ⟨p, fun j => ?_⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · rw [update_self, fractionalFamily_self, comp_apply, D.meridianEquiv_inr_mem hX hη]
        exact hp F.μ
      · rw [update_of_ne hj]
        exact (family_mem_lower_iff (φ := φ) (γ := γ) hj _ _).2.2 (hp j)⟩

/-- **The tuples of the second family** are those of the first and of the cores with a residue and
a label. -/
theorem twistTuple_bijective : Bijective (D.twistTuple hX hη) := by
  have hupd : ∀ {τ τ' : Fin (t + 1) → Circle} {u u' : Circle},
      update τ F.μ u = update τ' F.μ u' → u = u' ∧ ∀ j, j ≠ F.μ → τ j = τ' j :=
    fun {τ τ' u u'} e => ⟨by simpa using congrFun e F.μ,
      fun j hj => by simpa [hj] using congrFun e j⟩
  constructor
  · rintro (τ | ⟨⟨ρ, k⟩, l⟩) (τ' | ⟨⟨ρ', k'⟩, l'⟩) e <;>
      obtain ⟨h1, h2⟩ := hupd (congrArg Subtype.val e) <;>
      have h3 := (D.meridianEquiv hX hη).injective (Subtype.ext h1) <;>
      simp only [reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq, Prod.mk.injEq, Subtype.mk.injEq]
        at h3
    · refine congrArg Sum.inl (Subtype.ext (funext fun j => ?_))
      rcases eq_or_ne j F.μ with rfl | hj
      exacts [h3, h2 j hj]
    · obtain ⟨⟨hw, rfl⟩, rfl⟩ := h3
      obtain rfl : ρ = ρ' := Subtype.ext (funext fun j => by
        rcases eq_or_ne j F.μ with rfl | hj
        exacts [hw, h2 j hj])
      rfl
  · rintro ⟨τ, p, hp⟩
    have hμ : δ (τ F.μ) ∈ range (F.lower (p F.μ)) := by
      simpa [fractionalFamily_self] using hp F.μ
    obtain ⟨z, hz⟩ := (D.meridianEquiv hX hη).surjective ⟨τ F.μ, mem_iUnion.2 ⟨_, hμ⟩⟩
    have hzv := congrArg Subtype.val hz
    simp only at hzv
    rcases z with u | ⟨⟨w, k⟩, l⟩
    · have hc : IsCrossingTuple (range ∘ F.lower) (shiftedFamily F φ γ)
          (update τ F.μ u.1) := by
        refine ⟨p, fun j => ?_⟩
        rcases eq_or_ne j F.μ with rfl | hj
        · rw [update_self, shiftedFamily_self, comp_apply, ← D.meridianEquiv_inl_mem hX hη, hzv]
          exact hμ
        · rw [update_of_ne hj]
          exact (family_mem_lower_iff (δ := δ) hj _ _).1.2
            ((family_mem_lower_iff (φ := φ) (γ := γ) (δ := δ) hj _ _).2.1 (hp j))
      refine ⟨.inl ⟨_, hc⟩, Subtype.ext (funext fun j => ?_)⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · simp only [twistTuple, update_self]
        exact hzv
      · simp [twistTuple, hj]
    · have hc : IsCrossingTuple (range ∘ F.lower) F.core (update τ F.μ w.1) := by
        refine ⟨p, fun j => ?_⟩
        rcases eq_or_ne j F.μ with rfl | hj
        · rw [update_self, comp_apply, ← D.meridianEquiv_inr_mem hX hη w k l, hzv]
          exact hμ
        · rw [update_of_ne hj]
          exact (family_mem_lower_iff (φ := φ) (γ := γ) (δ := δ) hj _ _).2.1 (hp j)
      refine ⟨.inr ((⟨_, hc⟩, k), l), Subtype.ext (funext fun j => ?_)⟩
      rcases eq_or_ne j F.μ with rfl | hj
      · simp only [twistTuple, update_self]
        exact hzv
      · simp [twistTuple, hj]

/-- **The matching of the generators**: the second map leads the copy of a labelled generator to
it with the label shifted by the weight `wt`. -/
def generators (wt : Gen F.lower F.core × Fin q → ZMod m) :
    Gen F.lower (shiftedFamily F φ γ) ⊕ (Gen F.lower F.core × Fin q) × ZMod m ≃
      Gen F.lower (fractionalFamily F δ) :=
  ((Equiv.sumCongr (generatorEquiv D.isCurveFamily_first _)
      ((Equiv.prodShear (Equiv.refl _) fun p => Equiv.subRight (wt p)).trans
        (((generatorEquiv F.isCurveFamily_core _).prodCongr (Equiv.refl _)).prodCongr
          (Equiv.refl _)))).trans
    (Equiv.ofBijective _ (D.twistTuple_bijective hX hη))).trans
    (generatorEquiv (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots) _).symm

/-- The parameters of a matched generator. -/
theorem torusParam_generators (wt : Gen F.lower F.core × Fin q → ZMod m) :
    (∀ x, torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inl x)).1 =
      (D.twistTuple hX hη (.inl (generatorEquiv D.isCurveFamily_first _ x))).1) ∧
    ∀ y k l, torusParam (fractionalFamily F δ) (D.generators hX hη wt (.inr ((y, k), l))).1 =
      (D.twistTuple hX hη
        (.inr ((generatorEquiv F.isCurveFamily_core _ y, k), l - wt (y, k)))).1 :=
  ⟨fun _ => torusParam_mk (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots) _,
    fun _ _ _ => torusParam_mk (D.second.curve.isCurveFamily D.second.strands D.second.frame
      D.second.injective D.second.gap D.second.slots) _⟩

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
