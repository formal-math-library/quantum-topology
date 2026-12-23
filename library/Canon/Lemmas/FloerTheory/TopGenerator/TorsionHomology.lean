/-
The homology groups of the torsion generators at the levels below one, and the top generator.
-/
import Canon.Lemmas.FloerTheory.TopGenerator.Torsion

/-!
# The top generator as a generator of a homology group

On the torsion generators the complex `CF^{≤0}(a, b)` is graded by `[y, i] ↦ M y + 2 i`.  The chain
`θ` of `FloerAnalysis.IsTopGenerator` represents the generator of the last of its homology groups
that is not zero.

## Main definitions

* `FloerTheory.TopGenerator.torsionHomology`: the homology of the torsion generators in one degree.

## Main results

* `FloerTheory.TopGenerator.isTopGenerator_iff`: the group of the degree of `θ` has two elements, `0`
  and the class of `θ`, and those of higher degree are zero.
-/

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory.TopGenerator

section Quotient

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

/-- The quotient of a module `Z` of cycles by the boundaries in it, those in `B`. -/
abbrev cyclesModBoundaries (Z B : Submodule R V) : Type _ :=
  ↥Z ⧸ B.submoduleOf Z

/-- A quotient is free of rank one on the class of `θ` when no non-zero multiple of `θ` is in the
smaller module and every element is a multiple of `θ` up to it. -/
theorem exists_equiv_eq_one_iff {B Z : Submodule R V} {θ : V} (h : θ ∈ Z) :
    (∃ f : cyclesModBoundaries Z B ≃ₗ[R] R, f (Submodule.Quotient.mk ⟨θ, h⟩) = 1) ↔
      (∀ r : R, r • θ ∈ B → r = 0) ∧ ∀ v ∈ Z, ∃ r : R, v - r • θ ∈ B := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun r hr => ?_, fun v hv => ⟨f (Submodule.Quotient.mk ⟨v, hv⟩), ?_⟩⟩
    · have h0 : r • (Submodule.Quotient.mk ⟨θ, h⟩ : cyclesModBoundaries Z B) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 hr
      simpa [hf] using congrArg f h0
    · refine (Submodule.Quotient.eq (B.submoduleOf Z) (x := ⟨v, hv⟩)
        (y := f (Submodule.Quotient.mk ⟨v, hv⟩) • ⟨θ, h⟩)).1 (f.injective ?_)
      rw [Submodule.Quotient.mk_smul, map_smul, hf, smul_eq_mul, mul_one]
  · rintro ⟨h0, h1⟩
    refine ⟨(LinearEquiv.ofBijective (LinearMap.toSpanSingleton R _
      (Submodule.Quotient.mk ⟨θ, h⟩ : cyclesModBoundaries Z B)) ⟨?_, ?_⟩).symm, ?_⟩
    · refine (injective_iff_map_eq_zero _).2 fun r hr => h0 r ?_
      rw [LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero] at hr
      exact hr
    · refine fun q => Submodule.Quotient.induction_on _ q fun v => ?_
      obtain ⟨r, hr⟩ := h1 v v.2
      refine ⟨r, ?_⟩
      rw [LinearMap.toSpanSingleton_apply, ← Submodule.Quotient.mk_smul, eq_comm,
        Submodule.Quotient.eq]
      exact hr
    · rw [LinearEquiv.symm_apply_eq]
      exact (one_smul R _).symm

/-- The quotient is zero when every cycle is a boundary. -/
theorem subsingleton_cyclesModBoundaries_iff {B Z : Submodule R V} :
    Subsingleton (cyclesModBoundaries Z B) ↔ Z ≤ B := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf_eq_top]

end Quotient

section Graded

variable {R P : Type*} [CommRing R]

/-- For a map that carries the basis elements in `t` to combinations of elements of `s`, and the
others to combinations of the others, a combination of elements of `s` is an image exactly when it
is the image of a combination of elements of `t`. -/
theorem mem_range_iff_mem_map_supported {δ : Module.End R (P →₀ R)} {s t : Set P}
    (h : ∀ p q, δ (Finsupp.single p 1) q ≠ 0 → (p ∈ t ↔ q ∈ s)) {v : P →₀ R}
    (hv : v ∈ Finsupp.supported R R s) :
    v ∈ LinearMap.range δ ↔ v ∈ (Finsupp.supported R R t).map δ := by
  classical
  refine ⟨?_, fun ⟨w, _, hw⟩ => ⟨w, hw⟩⟩
  rintro ⟨w, rfl⟩
  have key : ∀ A C : Set P, (∀ p ∈ A, ∀ q, δ (Finsupp.single p 1) q ≠ 0 → q ∈ C) →
      ∀ u ∈ Finsupp.supported R R A, δ u ∈ Finsupp.supported R R C := fun A C hAC => by
    change Finsupp.supported R R A ≤ (Finsupp.supported R R C).comap δ
    rw [Finsupp.supported_eq_span_single, Submodule.span_le]
    rintro - ⟨p, hp, rfl⟩ q hq
    exact hAC p hp q (Finsupp.mem_support_iff.1 hq)
  have h1 : w.filter (· ∈ t) ∈ Finsupp.supported R R t :=
    (Finsupp.mem_supported' R _).2 fun p hp => Finsupp.filter_apply_neg (· ∈ t) _ hp
  have h2 : w.filter (· ∉ t) ∈ Finsupp.supported R R tᶜ :=
    (Finsupp.mem_supported' R _).2 fun p hp => Finsupp.filter_apply_neg (· ∉ t) _ hp
  have hw : δ w = δ (w.filter (· ∈ t)) + δ (w.filter (· ∉ t)) := by
    rw [← map_add, Finsupp.filter_add_filter_not]
  have h3 : δ (w.filter (· ∉ t)) = 0 := by
    refine Submodule.disjoint_def.1 (Finsupp.disjoint_supported_supported disjoint_compl_right) _
      ?_ (key tᶜ sᶜ (fun p hp q hq => (h p q hq).not.1 hp) _ h2)
    rw [← add_sub_cancel_left (δ (w.filter (· ∈ t))) (δ (w.filter (· ∉ t))), ← hw]
    exact sub_mem hv (key t s (fun p hp q hq => (h p q hq).1 hp) _ h1)
  exact ⟨w.filter (· ∈ t), h1, by rw [hw, h3, add_zero]⟩

end Graded

section Torsion

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {R : Type*} [CommRing R]

/-- The pairs `[y, i]` of a torsion generator and a level `i ≤ 0` that have degree `e`. -/
def torsionPairs (a b : Fin d → Set S) (z : S) (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ) :
    Set (↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ))) :=
  {p | IsTorsionGenerator a b z p.1 ∧ M p.1 + 2 * (p.2 : ℤ) = e}

section Groups

variable {a b : Fin d → Set S}
  (δ : Module.End R (↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ R)) (z : S)
  (M : ↥(torus a ∩ torus b) → ℤ) (e : ℤ)

/-- The cycles of degree `e` in the part of the torsion generators of `CF^{≤0}(a, b)`, for the
differential `δ` and the lift `M` of the relative grading. -/
def torsionCycles : Submodule R (↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ R) :=
  LinearMap.ker δ ⊓ Finsupp.supported R R (torsionPairs a b z M e)

/-- The homology of the part of the torsion generators of `CF^{≤0}(a, b)` in degree `e`: the cycles
of this degree modulo the boundaries of the chains of degree `e + 1`. -/
abbrev torsionHomology : Type _ :=
  cyclesModBoundaries (torsionCycles δ z M e)
    ((Finsupp.supported R R (torsionPairs a b z M (e + 1))).map δ)

end Groups

variable {a b : Fin d → Circle → S} {z : S}

/-- A differential that counts classes of index one has degree `-1` on the torsion generators. -/
theorem mem_torsionPairs_iff (ha : CurveFamily.IsCurveFamily a) (hb : CurveFamily.IsCurveFamily b)
    (hab : CurveFamily.Crosses a b) (hz : z ∈ offCurves (range ∘ a) (range ∘ b))
    {M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ}
    (hM : IsTorsionDegree (range ∘ a) (range ∘ b) z M)
    {c : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ↥(torus (range ∘ a) ∩ torus (range ∘ b)) →
      ℤ → R}
    (hc : ∀ x y n, c x y n ≠ 0 →
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1,
        IsMaslovIndex (range ∘ a) (range ∘ b) φ 1 ∧
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ n)
    (e : ℤ) (p q : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)))
    (h : levelDifferential c (Iic 0) (Finsupp.single p 1) q ≠ 0) :
    p ∈ torsionPairs (range ∘ a) (range ∘ b) z M (e + 1) ↔
      q ∈ torsionPairs (range ∘ a) (range ∘ b) z M e := by
  have h1 : c p.1 q.1 (p.2 - q.2) ≠ 0 := fun h0 => by
    refine h ?_
    rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
    refine finsum_induction (fun v : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)) →₀ R
      => v q = 0) rfl (fun u v hu hv => by simp [hu, hv]) fun q' => ?_
    by_cases hq : q' = q
    · rw [hq, h0, Finsupp.single_zero, Finsupp.zero_apply]
    · exact Finsupp.single_eq_of_ne' hq
  obtain ⟨φ, hμ, hn⟩ := hc _ _ _ h1
  have hz' : (∀ k, z ∉ range (a k)) ∧ ∀ k, z ∉ range (b k) := by
    simpa [offCurves, curveUnion] using hz
  obtain ⟨φ', -, -, -, hinv⟩ := exists_inverse_class ha hb hab p.1.2 q.1.2 φ
  obtain ⟨m, hm⟩ := CLS.exists_hasClassMultiplicity (a := range ∘ a) (b := range ∘ b) hz'.1 hz'.2 φ'
  have ht : IsTorsionGenerator (range ∘ a) (range ∘ b) z p.1 ↔
      IsTorsionGenerator (range ∘ a) (range ∘ b) z q.1 :=
    ⟨fun hp => isTorsionGenerator_of_areInOneSpinClass ha hb hab hz hp ⟨φ, 1, _, hμ, hn⟩,
      fun hq => isTorsionGenerator_of_areInOneSpinClass ha hb hab hz hq ⟨φ', -1, m, hinv _ hμ, hm⟩⟩
  refine ⟨fun ⟨hp, he⟩ => ⟨ht.1 hp, ?_⟩, fun ⟨hq, he⟩ => ⟨ht.2 hq, ?_⟩⟩
  · have := hM _ _ hp (ht.1 hp) φ 1 _ hμ hn
    omega
  · have := hM _ _ (ht.2 hq) hq φ 1 _ hμ hn
    omega

section Differential

variable {a b : Fin d → Set S} {z : S} {M : ↥(torus a ∩ torus b) → ℤ}
  {δ : Module.End R (↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ R)}

/-- For a differential of degree `-1` the homology in a degree is free on the class of a cycle when
the conditions on chains hold that allow all boundaries. -/
theorem exists_torsionHomology_equiv_iff
    (hδ : ∀ e p q, δ (Finsupp.single p 1) q ≠ 0 →
      (p ∈ torsionPairs a b z M (e + 1) ↔ q ∈ torsionPairs a b z M e)) {e : ℤ}
    {θ : ↥(torus a ∩ torus b) × ↥(Iic (0 : ℤ)) →₀ R} (h : θ ∈ torsionCycles δ z M e) :
    (∃ f : torsionHomology δ z M e ≃ₗ[R] R, f (Submodule.Quotient.mk ⟨θ, h⟩) = 1) ↔
      (∀ r : R, r • θ ∈ LinearMap.range δ → r = 0) ∧
        ∀ v ∈ torsionCycles δ z M e, ∃ r : R, v - r • θ ∈ LinearMap.range δ := by
  rw [exists_equiv_eq_one_iff h]
  refine and_congr (forall_congr' fun r => ?_) (forall₂_congr fun v hv => exists_congr fun r => ?_)
  · rw [mem_range_iff_mem_map_supported (hδ e) (Submodule.smul_mem _ r h.2)]
  · rw [mem_range_iff_mem_map_supported (hδ e) (sub_mem hv.2 (Submodule.smul_mem _ r h.2))]

/-- For a differential of degree `-1` the homology in a degree is zero when every cycle of this
degree is a boundary. -/
theorem subsingleton_torsionHomology_iff
    (hδ : ∀ e p q, δ (Finsupp.single p 1) q ≠ 0 →
      (p ∈ torsionPairs a b z M (e + 1) ↔ q ∈ torsionPairs a b z M e)) {e : ℤ} :
    Subsingleton (torsionHomology δ z M e) ↔
      ∀ v ∈ torsionCycles δ z M e, v ∈ LinearMap.range δ := by
  exact subsingleton_cyclesModBoundaries_iff.trans <|
    forall₂_congr fun v hv => (mem_range_iff_mem_map_supported (hδ e) hv.2).symm

end Differential

/-- **The top generator generates the last homology group**: for crossing circles and a basepoint
off them a chain `θ` represents the top generator exactly when the torsion generators are in one
`Spin^c` structure `s₀`, the group `HF^{≤0}(a, b, s₀)` has in some degree two elements, `0` and the
class of `θ`, and it is zero in every higher degree. -/
theorem isTopGenerator_iff {a b : Fin d → Circle → S} {z : S} (ha : CurveFamily.IsCurveFamily a)
    (hb : CurveFamily.IsCurveFamily b) (hab : CurveFamily.Crosses a b)
    (hz : z ∈ offCurves (range ∘ a) (range ∘ b))
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {θ : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2} :
    IsTopGenerator (range ∘ a) (range ∘ b) z J θ ↔
      (∀ y y', IsTorsionGenerator (range ∘ a) (range ∘ b) z y →
        IsTorsionGenerator (range ∘ a) (range ∘ b) z y' →
          AreInOneSpinClass (range ∘ a) (range ∘ b) z y y') ∧
      ∃ (M : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) → ℤ) (e : ℤ),
        IsTorsionDegree (range ∘ a) (range ∘ b) z M ∧
        ∃ h : θ ∈ torsionCycles (nonPositiveDifferential (range ∘ a) (range ∘ b) z J) z M e,
          (∃ f : torsionHomology (nonPositiveDifferential (range ∘ a) (range ∘ b) z J) z M e
              ≃ₗ[ZMod 2] ZMod 2, f (Submodule.Quotient.mk ⟨θ, h⟩) = 1) ∧
          ∀ e', e < e' → Subsingleton
            (torsionHomology (nonPositiveDifferential (range ∘ a) (range ∘ b) z J) z M e') := by
  have hc : ∀ (x y : ↥(torus (range ∘ a) ∩ torus (range ∘ b))) n,
      levelCount SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z J x.1 y.1 n ≠ 0 →
      ∃ φ : WhitneyClass (torus (range ∘ a)) (torus (range ∘ b)) x.1 y.1,
        IsMaslovIndex (range ∘ a) (range ∘ b) φ 1 ∧
          HasClassMultiplicity SymmetricProductSpace.mk (range ∘ a) (range ∘ b) z φ n := by
    intro x y n h
    unfold levelCount diskCount at h
    split_ifs at h with hn
    · exact absurd rfl h
    obtain ⟨φ, hφ⟩ := not_forall.1 (mt finsum_eq_zero_of_forall_eq_zero h)
    split_ifs at hφ with hc
    · exact ⟨φ, hc.1, (hc.2.2 n).2 rfl⟩
    · exact absurd rfl hφ
  refine and_congr_right fun _ => exists₂_congr fun M e => and_congr_right fun hM => ?_
  have hδ := mem_torsionPairs_iff ha hb hab hz hM hc
  have hv : ∀ e (v : ↥(torus (range ∘ a) ∩ torus (range ∘ b)) × ↥(Iic (0 : ℤ)) →₀ ZMod 2),
      v ∈ torsionCycles (nonPositiveDifferential (range ∘ a) (range ∘ b) z J) z M e ↔
        IsHomogeneousTorsion (range ∘ a) (range ∘ b) z M e v ∧
          nonPositiveDifferential (range ∘ a) (range ∘ b) z J v = 0 := fun e v => and_comm
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨(hv e θ).2 ⟨h1, h2⟩, (exists_torsionHomology_equiv_iff hδ _).2 ⟨fun r hr => ?_,
      fun v hv' => ?_⟩, fun e' he => (subsingleton_torsionHomology_iff hδ).2 fun v hv' =>
        h5 e' v he ((hv e' v).1 hv').1 ((hv e' v).1 hv').2⟩
    · rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
      · rfl
      · exact absurd (one_smul (ZMod 2) θ ▸ hr) h3
    · rcases h4 v ((hv e v).1 hv').1 ((hv e v).1 hv').2 with h | h
      · exact ⟨0, by rwa [zero_smul, sub_zero]⟩
      · exact ⟨1, by rwa [one_smul]⟩
  · rintro ⟨h, h1, h2⟩
    obtain ⟨h3, h4⟩ := (exists_torsionHomology_equiv_iff hδ h).1 h1
    refine ⟨((hv e θ).1 h).1, ((hv e θ).1 h).2, fun h0 => one_ne_zero (h3 1 ?_),
      fun v hv1 hv2 => ?_, fun e' v he hv1 hv2 => (subsingleton_torsionHomology_iff hδ).1 (h2 e' he) v
        ((hv e' v).2 ⟨hv1, hv2⟩)⟩
    · rwa [one_smul]
    · obtain ⟨r, hr⟩ := h4 v ((hv e v).2 ⟨hv1, hv2⟩)
      rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl
      · exact Or.inl (by rwa [zero_smul, sub_zero] at hr)
      · exact Or.inr (by rwa [one_smul] at hr)

end Torsion

end FloerTheory.TopGenerator
