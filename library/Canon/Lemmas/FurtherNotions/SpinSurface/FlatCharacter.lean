/-
Characters of the fundamental group of the complement of a flat set of codimension two.
-/
import Canon.Lemmas.SimplyConnectedFour.Position.PlaneRemoval
import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy

/-!
# Characters of the complement of a flat set of codimension two

Let `C` be a closed subset of a space `Y` which in charts is the locus `z = 0` of `ℂ × E`, and let
`f : X → Y` be an open embedding onto the complement of `C`.  A homomorphism from the fundamental
group of `X` to an abelian group extends to that of `Y` exactly when it is trivial on the meridians
of the charts.  The meridians of two charts which share a point of `C` are killed together, so
along a connected part of `C` one meridian decides.

## Main definitions

* `FurtherNotions.PlaneChart.circle`: the meridian of a chart as a free loop.
* `FurtherNotions.PlaneChart.IsTrivialAt`: a character is trivial on the meridian of a chart.

## Main results

* `FurtherNotions.PlaneChart.exists_comp_map_eq`: a character which is trivial on the
  meridians extends.
* `FurtherNotions.PlaneChart.IsTrivialAt.of_isPreconnected`: one meridian decides for a
  connected part of the set.
-/

open Set Topology unitInterval SimplyConnectedFour

noncomputable section

namespace FurtherNotions.PlaneChart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Y : Type*} [TopologicalSpace Y] {C : Set Y}

omit [NormedSpace ℝ E] in
/-- The points off the locus `z = 0` are off `C`. -/
theorem symm_notMem (c : PlaneChart E Y C) {q : ℂ × E} (hq : q.1 ≠ 0) :
    ((c.toHomeomorph.symm q : c.source) : Y) ∉ C := fun h => hq (by
  have h1 := (c.mem_iff _).1 h
  rwa [Homeomorph.apply_symm_apply] at h1)

/-- The meridian of a chart as a free loop: the unit circle of the first coordinate over the
origin. -/
def circle (c : PlaneChart E Y C) : C(Circle, ↥Cᶜ) where
  toFun z := ⟨c.toHomeomorph.symm ((z : ℂ), 0), symm_notMem c (Circle.coe_ne_zero z)⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_subtype_val.comp ?_) _
    exact c.toHomeomorph.symm.continuous.comp (by fun_prop)

omit [NormedSpace ℝ E] in
/-- The meridian of a chart, carried along a path, represents the free loop. -/
theorem representsLoop_circle (c : PlaneChart E Y C) {y₀ : ↥Cᶜ} (γ : Path c.base y₀) :
    FundamentalGroup.RepresentsLoop (FundamentalGroup.fundamentalGroupMulEquivOfPath γ
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk c.meridian))) (circle c) := by
  rw [FundamentalGroup.representsLoop_mulEquivOfPath_iff]
  refine FundamentalGroup.representsLoop_fromPath _ _ fun t => Subtype.ext ?_
  show ((c.toHomeomorph.symm ((Circle.exp (2 * Real.pi * t) : ℂ), 0) : c.source) : Y) =
    (c.toHomeomorph.symm (Complex.exp (2 * Real.pi * t * Complex.I), 0) : c.source)
  rw [Circle.coe_exp]
  push_cast
  rfl

section Character

variable {X : Type*} [TopologicalSpace X] {x₀ : X} {A : Type*} [Group A]

/-- The character `ξ` of a space `X` over `Y` is trivial on the meridian of the chart `c`: it is
trivial on the elements which represent a loop of `X` over that meridian. -/
def IsTrivialAt (c : PlaneChart E Y C) (f : X → Y) (ξ : FundamentalGroup X x₀ →* A) : Prop :=
  ∀ (δ : C(Circle, X)) (g : FundamentalGroup X x₀), (∀ z, f (δ z) = circle c z) →
    FundamentalGroup.RepresentsLoop g δ → ξ g = 1

/-- An open embedding onto the complement of `C` is a homeomorphism with it. -/
theorem exists_homeomorph {f : X → Y} (hf : IsOpenEmbedding f) (hfC : range f = Cᶜ) :
    ∃ e : X ≃ₜ ↥Cᶜ, ∀ x, (e x : Y) = f x := by
  refine ⟨(hf.toIsEmbedding.toHomeomorph).trans (Homeomorph.setCongr hfC), fun x => rfl⟩

/-- **Extension of characters.**  A character of the complement of `C` which is trivial on the
meridians of charts covering `C` extends to the whole space, and in one way only. -/
theorem exists_comp_map_eq {J : Type*} (hC : IsClosed C) (c : J → PlaneChart E Y C)
    (hcov : C ⊆ ⋃ j, (c j).source) [PathConnectedSpace X] {f : C(X, Y)} (hf : IsOpenEmbedding f)
    (hfC : range f = Cᶜ) {ξ : FundamentalGroup X x₀ →* A} (hξ : ∀ j, IsTrivialAt (c j) f ξ) :
    Function.Surjective (FundamentalGroup.map f x₀) ∧
      ∃ ξ' : FundamentalGroup Y (f x₀) →* A, ξ'.comp (FundamentalGroup.map f x₀) = ξ := by
  obtain ⟨e, he⟩ := exists_homeomorph hf hfC
  have hP : PathConnectedSpace ↥Cᶜ := e.surjective.pathConnectedSpace e.continuous
  obtain ⟨hs, hk⟩ := PlaneChart.surjective_map_val_and_ker hC c hcov (e x₀)
    fun j => PathConnectedSpace.somePath _ _
  have hfe : f = (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, Y)).comp (e : C(X, ↥Cᶜ)) :=
    ContinuousMap.ext fun x => (he x).symm
  subst hfe
  have hcomp : ∀ g, FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, Y)).comp (e : C(X, ↥Cᶜ))) x₀ g =
        FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, Y)) (e x₀)
          (FundamentalGroup.map (e : C(X, ↥Cᶜ)) x₀ g) := fun g =>
    FundamentalGroup.map_comp_apply _ _ _ _
  have hbij := FundamentalGroup.map_homeomorph_bijective e x₀
  have hsurj : Function.Surjective (FundamentalGroup.map
      ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, Y)).comp (e : C(X, ↥Cᶜ))) x₀) := fun y => by
    obtain ⟨p, hp⟩ := hs y
    obtain ⟨g, rfl⟩ := hbij.2 p
    exact ⟨g, (hcomp g).trans hp⟩
  let φ : FundamentalGroup X x₀ ≃* FundamentalGroup ↥Cᶜ (e x₀) :=
    MulEquiv.ofBijective (FundamentalGroup.map (e : C(X, ↥Cᶜ)) x₀) hbij
  have hker : (FundamentalGroup.map
      (⟨Subtype.val, continuous_subtype_val⟩ : C(↥Cᶜ, Y)) (e x₀)).ker ≤
        (ξ.comp φ.symm.toMonoidHom).ker := by
    rw [hk]
    refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨j, rfl⟩
    refine MonoidHom.mem_ker.2 ?_
    set m := FundamentalGroup.fundamentalGroupMulEquivOfPath
      (PathConnectedSpace.somePath (c j).base (e x₀))
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (c j).meridian))
    refine hξ j ((e.symm : C(↥Cᶜ, X)).comp (circle (c j))) (φ.symm m) (fun z => ?_) ?_
    · show ((e (e.symm (circle (c j) z)) : ↥Cᶜ) : Y) = _
      rw [e.apply_symm_apply]
    · rw [← FundamentalGroup.representsLoop_map_homeomorph_iff e]
      have h1 : FundamentalGroup.map (e : C(X, ↥Cᶜ)) x₀ (φ.symm m) = m := φ.apply_symm_apply m
      have h2 : (e : C(X, ↥Cᶜ)).comp ((e.symm : C(↥Cᶜ, X)).comp (circle (c j))) = circle (c j) :=
        ContinuousMap.ext fun z => e.apply_symm_apply _
      rw [h1, h2]
      exact representsLoop_circle (c j) _
  refine ⟨hsurj, (FundamentalGroup.map _ x₀).liftOfSurjective hsurj ⟨ξ, fun g hg => ?_⟩, ?_⟩
  · have h1 := hker (show FundamentalGroup.map (e : C(X, ↥Cᶜ)) x₀ g ∈ _ from
      MonoidHom.mem_ker.2 ((hcomp g).symm.trans (MonoidHom.mem_ker.1 hg)))
    have h2 : ξ (φ.symm (φ g)) = 1 := MonoidHom.mem_ker.1 h1
    rwa [MulEquiv.symm_apply_apply] at h2
  · refine MonoidHom.ext fun g => ?_
    rw [MonoidHom.comp_apply, MonoidHom.liftOfRightInverse_comp_apply]

/-- A chart is a chart of every open set which contains its domain. -/
def restrict (c : PlaneChart E Y C) (O : Set Y) (hO : c.source ⊆ O) :
    PlaneChart E ↥O (Subtype.val ⁻¹' C) where
  source := Subtype.val ⁻¹' c.source
  isOpen_source := c.isOpen_source.preimage continuous_subtype_val
  toHomeomorph :=
    { toFun := fun x => c.toHomeomorph ⟨x.1.1, x.2⟩
      invFun := fun q => ⟨⟨c.toHomeomorph.symm q, hO (c.toHomeomorph.symm q).2⟩,
        (c.toHomeomorph.symm q).2⟩
      left_inv := fun x => Subtype.ext (Subtype.ext (by
        show ((c.toHomeomorph.symm (c.toHomeomorph ⟨x.1.1, x.2⟩) : c.source) : Y) = _
        rw [Homeomorph.symm_apply_apply]))
      right_inv := fun q => c.toHomeomorph.apply_symm_apply q
      continuous_toFun := c.toHomeomorph.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
      continuous_invFun := ((continuous_subtype_val.comp
        c.toHomeomorph.symm.continuous).subtype_mk _).subtype_mk _ }
  mem_iff x := c.mem_iff ⟨x.1.1, x.2⟩

/-- **Charts with a common point of `C`.**  A character which is trivial on the meridian of one is
trivial on the meridian of the other. -/
theorem IsTrivialAt.of_mem (hC : IsClosed C) [PathConnectedSpace X] {f : C(X, Y)}
    (hf : IsOpenEmbedding f) (hfC : range f = Cᶜ) {ξ : FundamentalGroup X x₀ →* A}
    {c c' : PlaneChart E Y C} (h : IsTrivialAt c' f ξ) {y : Y} (hy : y ∈ C) (hyc : y ∈ c.source)
    (hyc' : y ∈ c'.source) : IsTrivialAt c f ξ := by
  intro δ g hδ hg
  set O : Set Y := Cᶜ ∪ c'.source
  have hO : IsOpen O := hC.isOpen_compl.union c'.isOpen_source
  have hfO : ∀ x, f x ∈ O := fun x => Or.inl (hfC ▸ mem_range_self x)
  let f' : C(X, ↥O) := ⟨fun x => ⟨f x, hfO x⟩, f.continuous.subtype_mk _⟩
  have hf' : IsOpenEmbedding f' := IsOpenEmbedding.of_comp f' hO.isOpenEmbedding_subtypeVal hf
  have hfC' : range f' = (Subtype.val ⁻¹' C)ᶜ := by
    ext x
    refine ⟨fun ⟨z, hz⟩ hx => ?_, fun hx => ?_⟩
    · have h1 : f z ∈ Cᶜ := hfC ▸ mem_range_self z
      exact h1 (by rw [show f z = x from congrArg Subtype.val hz]; exact hx)
    · obtain ⟨z, hz⟩ : (x : Y) ∈ range f := hfC ▸ hx
      exact ⟨z, Subtype.ext hz⟩
  obtain ⟨-, ξ', hξ'⟩ := exists_comp_map_eq (J := Unit) (hC.preimage continuous_subtype_val)
    (fun _ => restrict c' O subset_union_right)
    (fun x hx => mem_iUnion.2 ⟨(), (x.2.resolve_left fun h => h hx :)⟩) hf' hfC' (ξ := ξ)
    fun _ δ' g' hδ' hg' => h δ' g' (fun z => congrArg Subtype.val (hδ' z)) hg'
  rw [← hξ', MonoidHom.comp_apply]
  have hnull : FundamentalGroup.map f' x₀ g = 1 := by
    refine (hg.map f').eq_one_iff_nullhomotopic.2 ?_
    set e := (c.toHomeomorph ⟨y, hyc⟩).2
    have he : c.toHomeomorph.symm ((0 : ℂ), e) = ⟨y, hyc⟩ := by
      rw [show ((0 : ℂ), e) = c.toHomeomorph ⟨y, hyc⟩ from
        Prod.ext ((c.mem_iff ⟨y, hyc⟩).1 hy).symm rfl, Homeomorph.symm_apply_apply]
    have hmem : ∀ p : I × Circle, ((c.toHomeomorph.symm
        (((1 - (p.1 : ℝ) : ℝ) : ℂ) * (p.2 : ℂ), (p.1 : ℝ) • e) : c.source) : Y) ∈ O := by
      intro p
      by_cases hp : (p.1 : ℝ) = 1
      · refine Or.inr ?_
        rw [hp, sub_self, Complex.ofReal_zero, zero_mul, one_smul, he]
        exact hyc'
      · refine Or.inl (symm_notMem c (mul_ne_zero ?_ (Circle.coe_ne_zero _)))
        exact_mod_cast sub_ne_zero.2 (Ne.symm hp)
    refine ⟨⟨y, Or.inr hyc'⟩, ⟨{
      toFun := fun p => ⟨_, hmem p⟩
      continuous_toFun := ?_
      map_zero_left := fun z => Subtype.ext ?_
      map_one_left := fun z => Subtype.ext ?_ }⟩⟩
    · refine Continuous.subtype_mk (continuous_subtype_val.comp
        (c.toHomeomorph.symm.continuous.comp ?_)) _
      fun_prop
    · show ((c.toHomeomorph.symm _ : c.source) : Y) = f (δ z)
      rw [hδ z]
      show _ = ((c.toHomeomorph.symm ((z : ℂ), 0) : c.source) : Y)
      simp
    · show ((c.toHomeomorph.symm _ : c.source) : Y) = y
      simp [he]
  rw [hnull, map_one]

/-- **One meridian decides.**  If a character is trivial on the meridian of one chart at a
preconnected part `K` of `C`, it is trivial on the meridians of all charts at `K`. -/
theorem IsTrivialAt.of_isPreconnected {J : Type*} (hC : IsClosed C) (c : J → PlaneChart E Y C)
    [PathConnectedSpace X] {f : C(X, Y)} (hf : IsOpenEmbedding f) (hfC : range f = Cᶜ)
    {ξ : FundamentalGroup X x₀ →* A} {K : Set Y} (hK : IsPreconnected K) (hKC : K ⊆ C)
    (hcov : K ⊆ ⋃ j, (c j).source) {c₁ c₂ : PlaneChart E Y C} (h₁ : (K ∩ c₁.source).Nonempty)
    (h : IsTrivialAt c₁ f ξ) (h₂ : (K ∩ c₂.source).Nonempty) : IsTrivialAt c₂ f ξ := by
  obtain ⟨y₁, hy₁, hyc₁⟩ := h₁
  obtain ⟨y₂, hy₂, hyc₂⟩ := h₂
  have hopen : ∀ p : J → Prop, IsOpen (⋃ j, ⋃ _ : p j, (c j).source) := fun p =>
    isOpen_iUnion fun j => isOpen_iUnion fun _ => (c j).isOpen_source
  have hsub : K ⊆ ⋃ j, ⋃ _ : IsTrivialAt (c j) f ξ, (c j).source := by
    refine (isPreconnected_iff_subset_of_disjoint.1 hK _ _ (hopen _)
      (hopen fun j => ¬ IsTrivialAt (c j) f ξ) (fun y hy => ?_) ?_).resolve_right fun hn => ?_
    · obtain ⟨j, hj⟩ := mem_iUnion.1 (hcov hy)
      by_cases hjt : IsTrivialAt (c j) f ξ
      · exact Or.inl (mem_iUnion₂.2 ⟨j, hjt, hj⟩)
      · exact Or.inr (mem_iUnion₂.2 ⟨j, hjt, hj⟩)
    · refine eq_empty_iff_forall_notMem.2 fun y ⟨hy, hu, hv⟩ => ?_
      obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 hu
      obtain ⟨i, hit, hi⟩ := mem_iUnion₂.1 hv
      exact hit (hjt.of_mem hC hf hfC (hKC hy) hi hj)
    · obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (hn hy₁)
      exact hjt (h.of_mem hC hf hfC (hKC hy₁) hj hyc₁)
  obtain ⟨j, hjt, hj⟩ := mem_iUnion₂.1 (hsub hy₂)
  exact hjt.of_mem hC hf hfC (hKC hy₂) hyc₂ hj

end Character

end FurtherNotions.PlaneChart
