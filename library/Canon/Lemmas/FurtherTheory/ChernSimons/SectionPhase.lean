/-
The phases of sections of bordered fields with extensions of their boundary quotients.
-/
import Canon.FurtherTheory.InvariantLine
import Canon.Lemmas.FurtherTheory.ChernSimons.SectionCoordinate
import Canon.Lemmas.FurtherTheory.ChernSimons.Transfer

/-!
# Phases of sections

A section `q` of the bundle of a bordered field and an extension `Γ` of its boundary quotient give
the section `q Γ⁻¹`, which extends the given section over the boundary. For a potential `β` on the
universal total space a classifying map `F` and a relative cycle `y` give them the phase
`∫_y ⟨(q Γ⁻¹)^*η ∧ dΓ Γ⁻¹⟩ - β ((F q Γ⁻¹)_* y)`. With a generator of the line it is the value at `q`
and `Γ` of an invariant section.

## Main definitions

* `FurtherTheory.BorderedField.Section.shift`: the section `q Γ⁻¹`.
* `ChernSimons.UniversalData.sectionPhase`: the phase.

## Main results

* `ChernSimons.UniversalData.sectionPhase_image`, `ChernSimons.UniversalData.sectionPhase_join`,
  `ChernSimons.UniversalData.sectionPhase_neg`, `ChernSimons.UniversalData.sectionPhase_glued`: the
  phase under isomorphisms, disjoint unions, reversal and gluing.
-/

open Bundle MulOpposite Manifold FurtherTheory.BorderedField FurtherTheory.WessZuminoWitten
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherTheory.BorderedField.Section

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {W : ChernSimons.BorderedField I G} (q : Section W) (Γ : q.Extension)

/-- The section `q Γ⁻¹`. -/
def shift (y : W.carrier) : W.bundle.E :=
  op (Γ.1 y)⁻¹ • q y

/-- It is smooth. -/
theorem contMDiff_shift : ContMDiff W.IY W.IQ ∞ (q.shift Γ) :=
  W.isSmooth.contMDiff_smul.comp (q.contMDiff_toFun.prodMk Γ.2.1.inv)

/-- It is a section. -/
theorem proj_shift (y : W.carrier) : W.bundle.proj (q.shift Γ y) = y :=
  (W.bundle.proj_smul _ _).trans (q.proj_toFun y)

/-- It extends the given section over the boundary. -/
theorem shift_incl (x : W.circles.carrier) : q.shift Γ (W.incl x) = W.boundarySection x := by
  have h : Γ.1 (W.incl x) = q.quotient x := congrFun Γ.2.2 x
  rw [shift, h, q.toFun_incl, smul_smul, ← op_mul, mul_inv_cancel, op_one, one_smul]

end FurtherTheory.BorderedField.Section

namespace ChernSimons.UniversalData

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G]
  {EG BG : Type} [TopologicalSpace EG] [TopologicalSpace BG] [MulAction G EG] {ξ : EG → BG}
  {lam : AlgebraicTopology.singularCohomologyB ℤ BG ℤ 4} {D : UniversalData I G ξ lam}
  (β : (SmoothSimplex D.IP D.bundle.E 2 →₀ ℤ) →+ AddCircle (1 : ℝ))

/-- The phase of a section `q` and an extension `Γ` of its boundary quotient at a classifying map
and a relative cycle. -/
def sectionPhase {W : BorderedField I G} (q : Section W) (Γ : q.Extension) (a : D.Point W) :
    AddCircle (1 : ℝ) :=
  (chainIntegral W.IY (gaugeForm D.form (LieGroup.oneForm fun y =>
      W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1) a.2.surface.chain :
    AddCircle (1 : ℝ)) - β (pushChain (a.1.2.1.comp (q.contMDiff_shift Γ)) 2 a.2.surface.chain)

variable {β}

section Restrict

variable {W' W : BorderedField I G} {φ : W'.carrier → W.carrier} (hφ : ContMDiff W'.IY W.IY ∞ φ)
  {ψ : W'.bundle.E → W.bundle.E}
  (hψ : ψ ∈ PrincipalBundle.connectionMaps W.connection W'.connection) {q' : Section W'}
  {q : Section W} {Γ' : q'.Extension} {Γ : q.Extension} (hq : q ∘ φ = ψ ∘ q') (hΓ : Γ.1 ∘ φ = Γ'.1)

include hψ hq hΓ

omit [FiniteDimensional ℝ E] [IsTopologicalGroup G] in
/-- A bundle map that takes sections and extensions to each other takes the shifted sections to each
other. -/
theorem shift_comp_eq : q.shift Γ ∘ φ = ψ ∘ q'.shift Γ' := by
  funext y
  show op (Γ.1 (φ y))⁻¹ • q (φ y) = ψ (op (Γ'.1 y)⁻¹ • q' y)
  rw [hψ.2.1, ← hΓ]
  exact congrArg (op (Γ.1 (φ y))⁻¹ • ·) (congrFun hq y)

include hφ

/-- The two-form of the phase pulls back along a bundle map. -/
theorem pullback_sectionPhase_form :
    pullback W'.IY W.IY φ (gaugeForm D.form (LieGroup.oneForm fun y =>
      W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1) =
      gaugeForm D.form (LieGroup.oneForm fun y =>
        W'.connection (q'.shift Γ' y) ∘L mfderiv W'.IY W'.IQ (q'.shift Γ') y) Γ'.1 := by
  rw [pullback_gaugeForm _ _ (Γ.2.1.mdifferentiable (by simp)) (hφ.mdifferentiable (by simp)), hΓ]
  congr 1
  funext y
  refine ContinuousAlternatingMap.ext fun v => ?_
  have h1 := mfderiv_comp y (g := q.shift Γ) (f := φ)
    ((q.contMDiff_shift Γ _).mdifferentiableAt (by simp)) ((hφ y).mdifferentiableAt (by simp))
  have h2 := mfderiv_comp y (g := ψ) (f := q'.shift Γ')
    ((hψ.1 _).mdifferentiableAt (by simp)) ((q'.contMDiff_shift Γ' y).mdifferentiableAt (by simp))
  have key : ∀ f g : W'.carrier → W.bundle.E, f = g →
      W.connection (f y) (mfderiv W'.IY W.IQ f y (v 0)) =
        W.connection (g y) (mfderiv W'.IY W.IQ g y (v 0)) := by
    rintro f _ rfl
    rfl
  have h := key _ _ (shift_comp_eq hψ hq hΓ)
  rw [h1, h2] at h
  exact h.trans (DFunLike.congr_fun (hψ.2.2 (q'.shift Γ' y)) _)

/-- The phase of the image of a chain under a bundle map. -/
theorem sectionPhase_restrict {a' : D.Point W'} {a : D.Point W} (ha : a'.1.1 = a.1.1 ∘ ψ)
    (c : SmoothSimplex W'.IY W'.carrier 2 →₀ ℤ) :
    (chainIntegral W.IY (gaugeForm D.form (LieGroup.oneForm fun y =>
        W.connection (q.shift Γ y) ∘L mfderiv W.IY W.IQ (q.shift Γ) y) Γ.1) (pushChain hφ 2 c) :
        AddCircle (1 : ℝ)) -
          β (pushChain (a.1.2.1.comp (q.contMDiff_shift Γ)) 2 (pushChain hφ 2 c)) =
      (chainIntegral W'.IY (gaugeForm D.form (LieGroup.oneForm fun y =>
        W'.connection (q'.shift Γ' y) ∘L mfderiv W'.IY W'.IQ (q'.shift Γ') y) Γ'.1) c :
        AddCircle (1 : ℝ)) - β (pushChain (a'.1.2.1.comp (q'.contMDiff_shift Γ')) 2 c) := by
  rw [chainIntegral_pushChain, pullback_sectionPhase_form hφ hψ hq hΓ, pushChain_pushChain]
  refine congrArg (_ - β ·) (pushChain_congr _ _ (fun y => ?_) 2 c)
  show a.1.1 ((q.shift Γ ∘ φ) y) = a'.1.1 (q'.shift Γ' y)
  rw [shift_comp_eq hψ hq hΓ, ha]
  rfl

end Restrict

/-- The phase under a map of bordered fields. -/
theorem sectionPhase_image {W' W : BorderedField I G} {h : W'.Hom W} {a' : D.Point W'}
    {a : D.Point W} (ha : D.IsImage h a' a) {q' : Section W'} {q : Section W} {Γ' : q'.Extension}
    {Γ : q.Extension} (hq : q ∘ h.base = h.map ∘ q') (hΓ : Γ.1 ∘ h.base = Γ'.1) :
    sectionPhase β q' Γ' a' = sectionPhase β q Γ a := by
  rw [sectionPhase, sectionPhase, ha.2.1]
  exact (sectionPhase_restrict h.contMDiff_base h.mem_connectionMaps hq hΓ ha.1 _).symm

/-- The phase of a disjoint union. -/
theorem sectionPhase_join {W₁ W₂ W : BorderedField I G} {h₁ : W₁.Hom W} {h₂ : W₂.Hom W}
    {a₁ : D.Point W₁} {a₂ : D.Point W₂} {a : D.Point W} (ha : D.IsJoin h₁ h₂ a₁ a₂ a)
    {q₁ : Section W₁} {q₂ : Section W₂} {q : Section W} {Γ₁ : q₁.Extension} {Γ₂ : q₂.Extension}
    {Γ : q.Extension} (hq₁ : q ∘ h₁.base = h₁.map ∘ q₁) (hq₂ : q ∘ h₂.base = h₂.map ∘ q₂)
    (hΓ₁ : Γ.1 ∘ h₁.base = Γ₁.1) (hΓ₂ : Γ.1 ∘ h₂.base = Γ₂.1) :
    sectionPhase β q₁ Γ₁ a₁ + sectionPhase β q₂ Γ₂ a₂ = sectionPhase β q Γ a := by
  rw [sectionPhase, sectionPhase, sectionPhase,
    ← sectionPhase_restrict h₁.contMDiff_base h₁.mem_connectionMaps hq₁ hΓ₁ ha.1,
    ← sectionPhase_restrict h₂.contMDiff_base h₂.mem_connectionMaps hq₂ hΓ₂ ha.2.1,
    ha.2.2.1, map_add, map_add, map_add, AddCircle.coe_add]
  abel

/-- The phase after reversal of the orientations. -/
theorem sectionPhase_neg {W : BorderedField I G} {q' : Section W.reverse} {q : Section W}
    {Γ' : q'.Extension} {Γ : q.Extension} (hq : q.toFun = q'.toFun) (hΓ : Γ.1 = Γ'.1)
    (a : D.Point W) : sectionPhase β q' Γ' (Point.neg D a) = -sectionPhase β q Γ a := by
  have hid : (id : W.bundle.E → W.bundle.E) ∈
      PrincipalBundle.connectionMaps W.connection W.reverse.connection :=
    ⟨contMDiff_id, fun _ _ => rfl, fun q => by rw [mfderiv_id]; rfl⟩
  have h := sectionPhase_restrict (β := β) (W' := W.reverse) (W := W) (φ := id) (q := q) (q' := q')
    (Γ := Γ) (Γ' := Γ') (a' := Point.neg D a) (a := a) contMDiff_id hid hq hΓ rfl
      (-a.2.surface.chain)
  rw [pushChain_eq_self _ fun _ => rfl] at h
  refine h.symm.trans ?_
  rw [sectionPhase, map_neg, map_neg, map_neg, AddCircle.coe_neg]
  abel

/-- The phase after cutting. -/
theorem sectionPhase_glued {W : BorderedField I G} {C : W.Cut} {a' : D.Point C.cut} {a : D.Point W}
    (ha : D.IsGlued C a' a) {q' : Section C.cut} {q : Section W} {Γ' : q'.Extension}
    {Γ : q.Extension} (hq : q ∘ C.glue = C.glueMap ∘ q') (hΓ : Γ.1 ∘ C.glue = Γ'.1) :
    sectionPhase β q' Γ' a' = sectionPhase β q Γ a := by
  rw [sectionPhase, sectionPhase, ha.2.1]
  exact (sectionPhase_restrict C.isCutAlong.2.2.2.2.2.1.1 C.glueMap_mem hq hΓ ha.1 _).symm

end ChernSimons.UniversalData
