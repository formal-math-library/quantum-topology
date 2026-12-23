/-
Orientation-preserving maps of complete hyperbolic 3-manifolds as maps of oriented manifolds.
-/
import Canon.Lemmas.Hyperbolic.DevelopingMapExistence
import Canon.Lemmas.Hyperbolic.Orientation.Manifold
import Canon.Lemmas.TopManifold.DomainImage

/-!
# Orientation-preserving maps of hyperbolic 3-manifolds

An orientation `ω` of `ℝ³`, where hyperbolic space lies by its coordinates `(Re z, Im z, t)`, gives
each oriented hyperbolic 3-manifold `H³/Γ` one orientation, which the covering by hyperbolic space
carries `ω` to.  A map of such manifolds preserves orientation, which is defined by a lift to
hyperbolic space, exactly when it preserves these orientations near every point.

## Main definitions

* `Hyperbolic.CompleteStructure.IsCoveredBy S ω o`: the covering carries `ω` to `o`.

## Main results

* `Hyperbolic.CompleteStructure.existsUnique_isCoveredBy`
* `Hyperbolic.CompleteStructure.preservesOrientation_iff`
-/

noncomputable section

open Set Topology Filter TopManifold FiniteTypeFoundations.LocalDegree

namespace Hyperbolic

section Local

variable {n : ℕ} [NeZero n] {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {o : TopManifold.Orientation n X} {o' : TopManifold.Orientation n Y} {f : X → Y}

/-- A map between manifolds without boundary preserves orientation near each point of an open set
when it carries the classes of the one orientation there to those of the other. -/
theorem forall_exists_preservesOn_iff (hX : IsTopologicalManifold n X)
    (hY : IsTopologicalManifold n Y) (hX' : manifoldInterior n X = univ)
    (hY' : manifoldInterior n Y = univ) {A : Set X} (hA : IsOpen A) :
    (∀ x ∈ A, ∃ U ⊆ A, IsOpen U ∧ x ∈ U ∧ o.PreservesOn o' f U) ↔
      ∀ x ∈ A, Carries (localClass o) (localClass o') f x := by
  have chart : ∀ {Z : Type} [TopologicalSpace Z], IsTopologicalManifold n Z →
      manifoldInterior n Z = univ → ∀ z : Z,
        ∃ φ : OpenPartialHomeomorph Z (EuclideanSpace ℝ (Fin n)), z ∈ φ.source :=
    fun hZ hZ' z => (hZ.exists_chart z).resolve_right fun ⟨Φ, hΦ, h0⟩ =>
      (hZ'.superset (mem_univ z) : z ∈ manifoldInterior n _) ⟨Φ, hΦ, h0⟩
  have emb : ∀ {U : Set X}, IsOpen U → ContinuousOn f U → InjOn f U →
      IsOpenEmbedding (U.domRestrict f) := fun {U} hU hc hi => by
    refine .of_continuous_injective_isOpenMap hc.domRestrict hi.injective
      (isOpenMap_of_injective_of_euclidean_charts (fun x => ?_) (chart hY hY') hc.domRestrict
        hi.injective)
    have : Nonempty U := ⟨x⟩
    obtain ⟨φ, hφ⟩ := chart hX hX' x
    exact ⟨(hU.isOpenEmbedding_subtypeVal.toOpenPartialHomeomorph _).trans φ, by simpa using hφ⟩
  constructor
  · intro h x hx
    obtain ⟨U, -, hU, hxU, hp⟩ := h x hx
    obtain ⟨hm, hc, hi, -⟩ := (Orientation.preservesOn_iff_of_isOpen hU).1 hp
    have hint : ∀ z, z ∈ manifoldInterior n X := fun z => hX'.superset (mem_univ z)
    let j : U → {p : ↥(manifoldInterior n X) // (p : X) ∈ U} := fun z => ⟨⟨z, hint z⟩, z.2⟩
    have hj : Continuous j := (continuous_subtype_val.subtype_mk _).subtype_mk _
    have hc' : ContinuousOn f U := continuousOn_iff_continuous_domRestrict.2
      ((continuous_subtype_val.comp hc).comp hj)
    have hi' : InjOn f U := fun a ha b hb e =>
      congrArg (fun p => p.1.1) (@hi (j ⟨a, ha⟩) (j ⟨b, hb⟩) (Subtype.ext e))
    exact (preservesOn_iff hX hY hU (emb hU hc' hi')).1 hp x hxU (hint x)
  · intro h x hx
    obtain ⟨U, hU, ⟨y, hyU⟩, hy, hc, hi, -⟩ := id (h x hx)
    change y = x at hy
    subst hy
    have hV := hU.inter hA
    refine ⟨U ∩ A, inter_subset_right, hV, ⟨hyU, hx⟩, (preservesOn_iff hX hY hV
      (emb hV (hc.mono inter_subset_left) (hi.mono inter_subset_left))).2 fun z hz _ => h z hz.2⟩

end Local

/-- An orientation of `ℝ³` is the standard class or its negative. -/
theorem localClass_eq_or_eq_neg (ω : TopManifold.Orientation 3 E3) :
    localClass ω = stdClass ∨ localClass ω = -stdClass := by
  have hE := IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := E3) (n := 3)
  have hω : IsFamilyOn (localClass ω) univ := manifoldInterior_space ▸ isFamilyOn_localClass ω hE
  refine (carries_or_carries_neg hω isFamilyOn_stdClass isPreconnected_univ
    (f := id) (isOpen_univ.isOpenEmbedding_subtypeVal) (mapsTo_univ _ _)).imp (fun h => ?_)
    fun h => ?_ <;>
  exact funext fun u => (Carries.self (localClass ω) u).unique (h u (mem_univ u))

namespace CompleteStructure

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (S : CompleteStructure X)
  (T : CompleteStructure Y)

/-- The orientation `o` of a hyperbolic 3-manifold comes from the orientation `ω` of `ℝ³`: the
covering by hyperbolic space, read in the coordinates of `ℝ³`, carries `ω` to `o` near every
point. -/
def IsCoveredBy (ω : TopManifold.Orientation 3 E3) (o : TopManifold.Orientation 3 X) : Prop :=
  ∀ v ∈ range UpperHalfSpace.coordinates, ∃ U ⊆ range UpperHalfSpace.coordinates,
    IsOpen U ∧ v ∈ U ∧ ω.PreservesOn o S.coordProj U

variable {S T}

theorem isTopologicalManifold_and_manifoldInterior_eq (S : CompleteStructure X) :
    IsTopologicalManifold 3 X ∧ manifoldInterior 3 X = univ := by
  have := S.t2Space_and_secondCountableTopology.1
  refine ⟨S.isTopologicalManifold, eq_univ_of_forall fun x {_} hx => ?_⟩
  rw [S.boundary_eq_empty] at hx
  exact hx

theorem isCoveredBy_iff {ω : TopManifold.Orientation 3 E3} {o : TopManifold.Orientation 3 X} :
    S.IsCoveredBy ω o ↔
      ∀ p : UpperHalfSpace, Carries (localClass ω) (localClass o) S.coordProj p.coordinates := by
  obtain ⟨hX, hX'⟩ := S.isTopologicalManifold_and_manifoldInterior_eq
  exact (forall_exists_preservesOn_iff
    (IsTopologicalManifold.of_chartedSpace_euclideanSpace (X := E3) (n := 3)) hX
    manifoldInterior_space hX' isOpenEmbedding_coordinates.isOpen_range).trans forall_mem_range

/-- A map has a lift of degree one everywhere exactly when it carries the classes of the one
manifold that come from hyperbolic space to those of the other. -/
theorem exists_lift_carries_iff {ν : ClassFamily 3 X} {ν' : ClassFamily 3 Y}
    (hν' : ∀ y, ν' y ≠ -ν' y)
    (hS : ∀ p : UpperHalfSpace, Carries stdClass ν S.coordProj p.coordinates)
    (hT : ∀ p : UpperHalfSpace, Carries stdClass ν' T.coordProj p.coordinates) {h : X → Y} :
    (∃ f : C(UpperHalfSpace, UpperHalfSpace), (∀ p, T.proj (f p) = h (S.proj p)) ∧
        ∀ p : UpperHalfSpace, Carries stdClass stdClass (coordMap f) p.coordinates) ↔
      ∀ x, Carries ν ν' h x := by
  have := S.t2Space_and_secondCountableTopology.1
  have hR := isOpenEmbedding_coordinates.isOpen_range
  have key : ∀ f : UpperHalfSpace → UpperHalfSpace, (∀ p, T.proj (f p) = h (S.proj p)) →
      ∀ p : UpperHalfSpace, T.coordProj ∘ coordMap f =ᶠ[𝓝 p.coordinates] h ∘ S.coordProj :=
    fun f hf p => by
      filter_upwards [hR.mem_nhds ⟨p, rfl⟩]
      rintro _ ⟨q, rfl⟩
      rw [Function.comp_apply, Function.comp_apply, coordMap_apply, coordProj_apply,
        coordProj_apply, hf]
  constructor
  · rintro ⟨f, hf, hC⟩ x
    obtain ⟨p, rfl⟩ := S.proj_surj x
    have h₁ := ((hC p).comp (g := T.coordProj) (κ := ν') (by
      rw [coordMap_apply]; exact hT (f p))).congr (key f hf p)
    obtain ⟨U, hU, -, hpU, -, hemb⟩ := S.exists_isOpenEmbedding_coordProj p
    exact S.coordProj_apply p ▸ Carries.of_comp hU hpU hemb (hS p) h₁
  · intro hh
    have hc : Continuous h := continuous_iff_continuousAt.2 fun x => by
      obtain ⟨U, hU, ⟨y, hyU⟩, hy, hc, -⟩ := hh x
      exact hc.continuousAt (hU.mem_nhds (hy ▸ hyU))
    let p₀ := UpperHalfSpace.mk 0 1 one_pos
    obtain ⟨e₀, he₀⟩ := T.proj_surj (h (S.proj p₀))
    obtain ⟨f, ⟨-, hf⟩, -⟩ := T.proj_isCoveringMap.existsUnique_continuousMap_lifts
      ⟨h ∘ S.proj, hc.comp S.proj_continuous⟩ p₀ e₀ he₀
    refine ⟨f, congrFun hf, fun p => ?_⟩
    have h₁ : Carries stdClass ν' (T.coordProj ∘ coordMap f) p.coordinates :=
      ((hS p).comp (hh _)).congr (key f (congrFun hf) p).symm
    obtain ⟨V, hV, ⟨v, hvV⟩, hv, -, hi, -⟩ := id h₁
    obtain ⟨r, hr, hB⟩ := Metric.isOpen_iff.1 (hV.inter hR) p.coordinates ⟨hv ▸ hvV, p, rfl⟩
    obtain ⟨d, hd, hdeg⟩ := exists_mapDegree Metric.isOpen_ball
      (convex_ball p.coordinates r).isPreconnected (g := coordMap f) (by
        intro w hw
        obtain ⟨q, rfl⟩ := (hB hw).2
        refine ((isOpenEmbedding_coordinates.continuousAt_iff).1 ?_).continuousWithinAt
        rw [show coordMap f ∘ UpperHalfSpace.coordinates = fun p => (f p).coordinates from
          funext (coordMap_apply f)]
        exact (continuous_coordinates.comp f.continuous).continuousAt)
      fun a ha b hb e => hi (hB ha).1 (hB hb).1 (congrArg T.coordProj e)
    have h₂ := hdeg _ (Metric.mem_ball_self hr)
    rcases hd with rfl | rfl
    · simpa using h₂
    · have h₃ := h₂.comp (g := T.coordProj) (κ := (-1 : ℤ) • ν') (by
        rw [coordMap_apply]; exact Carries.zsmul (hT (f p)) (-1))
      rw [neg_one_smul] at h₃
      exact absurd (h₁.unique h₃) (hν' _)

/-- The orientation of a hyperbolic 3-manifold that comes from an orientation of `ℝ³`. -/
theorem existsUnique_isCoveredBy (hS : S.IsOriented) (ω : TopManifold.Orientation 3 E3) :
    ∃! o : TopManifold.Orientation 3 X, S.IsCoveredBy ω o := by
  obtain ⟨hX, hX'⟩ := S.isTopologicalManifold_and_manifoldInterior_eq
  have := hX.t2Space
  have hint : ∀ x, x ∈ manifoldInterior 3 X := fun x => hX'.superset (mem_univ x)
  obtain ⟨o₀⟩ := S.isOriented_iff_nonempty_orientation.1 hS
  have h₀ := isFamilyOn_localClass o₀ hX
  obtain ⟨μ, hμ, hμS⟩ : ∃ μ : ClassFamily 3 X, IsFamilyOn μ (manifoldInterior 3 X) ∧
      ∀ p : UpperHalfSpace, Carries (localClass ω) μ S.coordProj p.coordinates := by
    rcases S.carries_or_carries_neg_coordProj (hX' ▸ h₀) with h | h <;>
      rcases localClass_eq_or_eq_neg ω with e | e <;> rw [e]
    · exact ⟨_, h₀, h⟩
    · exact ⟨_, h₀.neg, fun p => (h p).neg⟩
    · exact ⟨_, h₀.neg, h⟩
    · exact ⟨_, h₀, fun p => by simpa using (h p).neg⟩
  obtain ⟨o, ho⟩ := exists_orientation hX hμ
  refine ⟨o, isCoveredBy_iff.2 fun p => (hμS p).congr_target (ho _ (hint _)).symm,
    fun o' ho' => ?_⟩
  have h : localClass o' = localClass o := funext fun x => by
    obtain ⟨p, rfl⟩ := S.proj_surj x
    rw [← S.coordProj_apply]
    exact ((isCoveredBy_iff.1 ho' p).unique (hμS p)).trans (ho _ (hint _)).symm
  have hext : ∀ {x : ↥(manifoldInterior 3 X)}
      {a b : LocalOrientation ℤ 3 ↥(manifoldInterior 3 X) x}, a.val = b.val → a = b := by
    rintro x ⟨a, ha⟩ ⟨b, hb⟩ rfl
    rfl
  have key : o'.toFun = o.toFun := funext fun x => hext <|
    (AlgebraicTopology.homologyAlong.bijective_map ℤ _
      (isOpen_manifoldInterior hX).isOpenEmbedding_subtypeVal x 3).injective
      ((localClass_eq o' x).trans ((congrFun h x).trans (localClass_eq o x).symm))
  cases o
  cases o'
  congr

/-- **Orientation-preserving maps of hyperbolic 3-manifolds.**  Let `ω` be an orientation of `ℝ³`.
A map `h` of hyperbolic 3-manifolds preserves orientation exactly when these are oriented manifolds,
by the orientations that come from `ω`, and `h` preserves them near every point. -/
theorem preservesOrientation_iff (ω : TopManifold.Orientation 3 E3) {h : X → Y} :
    S.PreservesOrientation T h ↔
      ∃ (o : TopManifold.Orientation 3 X) (o' : TopManifold.Orientation 3 Y),
        S.IsCoveredBy ω o ∧ T.IsCoveredBy ω o' ∧
          ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ o.PreservesOn o' h U := by
  obtain ⟨hX, hX'⟩ := S.isTopologicalManifold_and_manifoldInterior_eq
  obtain ⟨hY, hY'⟩ := T.isTopologicalManifold_and_manifoldInterior_eq
  have := hY.t2Space
  have lift : ∀ {f : C(UpperHalfSpace, UpperHalfSpace)}, (∀ p : UpperHalfSpace,
      ∃ U ⊆ range UpperHalfSpace.coordinates, IsOpen U ∧ p.coordinates ∈ U ∧
        PreservesStandardOrientation (coordMap f) U) ↔
      ∀ p : UpperHalfSpace, Carries stdClass stdClass (coordMap f) p.coordinates := by
    refine fun {f} => ⟨fun hf p => ?_, fun hf p => ?_⟩
    · obtain ⟨U, -, hU, hpU, hP⟩ := hf p
      obtain ⟨hc, hi⟩ := hP.continuousOn_injOn hU
      exact (preservesStandardOrientation_iff hU hc hi).1 hP _ hpU
    · obtain ⟨U, hU, ⟨v, hvU⟩, hv, hc, hi, -⟩ := hf p
      have hV := hU.inter isOpenEmbedding_coordinates.isOpen_range
      refine ⟨_, inter_subset_right, hV, ⟨hv ▸ hvU, p, rfl⟩, (preservesStandardOrientation_iff hV
        (hc.mono inter_subset_left) (hi.mono inter_subset_left)).2 ?_⟩
      rintro _ ⟨-, q, rfl⟩
      exact hf q
  have main : ∀ {o : TopManifold.Orientation 3 X} {o' : TopManifold.Orientation 3 Y},
      S.IsCoveredBy ω o → T.IsCoveredBy ω o' →
      ((∃ f : C(UpperHalfSpace, UpperHalfSpace), (∀ p, T.proj (f p) = h (S.proj p)) ∧
          ∀ p : UpperHalfSpace, Carries stdClass stdClass (coordMap f) p.coordinates) ↔
        ∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ o.PreservesOn o' h U) := by
    intro o o' ho ho'
    have hne : ∀ y, localClass o' y ≠ -localClass o' y := fun y =>
      (isFamilyOn_localClass o' hY).ne_neg (hY'.superset (mem_univ y))
    have hloc : (∀ x, ∃ U, IsOpen U ∧ x ∈ U ∧ o.PreservesOn o' h U) ↔
        ∀ x, Carries (localClass o) (localClass o') h x := by
      simpa using forall_exists_preservesOn_iff (f := h) hX hY hX' hY' isOpen_univ
    rw [isCoveredBy_iff] at ho ho'
    rcases localClass_eq_or_eq_neg ω with e | e <;> rw [e] at ho ho'
    · exact (exists_lift_carries_iff hne ho ho').trans hloc.symm
    · refine (exists_lift_carries_iff (ν := -localClass o) (ν' := -localClass o')
        (fun y hy => hne y (neg_injective hy)) (fun p => by simpa using (ho p).neg)
        fun p => by simpa using (ho' p).neg).trans (hloc.trans (forall_congr' fun x =>
          ⟨Carries.neg, fun hx => by simpa using hx.neg⟩)).symm
  constructor
  · rintro ⟨f, hf, hp, hS, hT⟩
    obtain ⟨o, ho, -⟩ := existsUnique_isCoveredBy hS ω
    obtain ⟨o', ho', -⟩ := existsUnique_isCoveredBy hT ω
    exact ⟨o, o', ho, ho', (main ho ho').1 ⟨f, hf, lift.1 hp⟩⟩
  · rintro ⟨o, o', ho, ho', hp⟩
    obtain ⟨f, hf, hC⟩ := (main ho ho').2 hp
    exact ⟨f, hf, lift.2 hC, S.isOriented_iff_nonempty_orientation.2 ⟨o⟩,
      T.isOriented_iff_nonempty_orientation.2 ⟨o'⟩⟩

end CompleteStructure

end Hyperbolic

end
