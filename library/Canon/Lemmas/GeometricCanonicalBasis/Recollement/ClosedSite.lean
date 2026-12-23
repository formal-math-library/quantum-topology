import Canon.Lemmas.GeometricCanonicalBasis.Recollement.ClosedLift
import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic

/-!
# The pro-étale site of a closed subscheme

Let `i : Z ⟶ X` be a closed immersion. The base change from the pro-étale site of `X` to that of `Z`
is cover dense and locally full. So the direct image of sheaves along `i` is fully faithful. If `X`
is the union of `Z` and a retrocompact open subscheme `U`, then a sieve in the pro-étale site of `X`
is covering as soon as it contains all schemes over `U` and its restriction to `Z` is covering. So
the direct image is exact.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {Z X : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]

set_option backward.isDefEq.respectTransparency false in
/-- Weakly étale schemes over a closed subscheme are covered by base changes. -/
instance isCoverDense_proEtBaseChange :
    (proEtBaseChange i).IsCoverDense (Scheme.ProEt.topology Z) where
  is_cover W := by
    let g : W ⟶ (proEtBaseChange i).obj (.mk (𝟙 X)) :=
      MorphismProperty.Over.homMk (pullback.lift (W.hom ≫ i) W.hom (Category.comp_id _))
        (pullback.lift_snd _ _ _)
    exact mem_topology_of_forall_lift i g _ fun V' _ f b _ ↦ Presieve.in_coverByImage _ b

/-- Base change to a closed subscheme is locally full. -/
instance isLocallyFull_proEtBaseChange :
    (proEtBaseChange i).IsLocallyFull (Scheme.ProEt.topology Z) where
  functorPushforward_imageSieve_mem {U V} f := by
    let e := PreservesLimitPair.iso (proEtBaseChange i) U V
    let g := prod.lift (𝟙 _) f ≫ e.inv
    have hg₁ : g ≫ (proEtBaseChange i).map prod.fst = 𝟙 _ := by
      rw [Category.assoc, PreservesLimitPair.iso_inv_fst]
      exact prod.lift_fst _ _
    have hg₂ : g ≫ (proEtBaseChange i).map prod.snd = f := by
      rw [Category.assoc, PreservesLimitPair.iso_inv_snd]
      exact prod.lift_snd _ _
    refine mem_topology_of_forall_lift i g _ fun V' _ a b h ↦ ?_
    have hb : b = (proEtBaseChange i).map (a ≫ prod.fst) := by
      rw [Functor.map_comp, ← h, Category.assoc, hg₁, Category.comp_id]
    refine ⟨V', a ≫ prod.fst, 𝟙 _, ⟨a ≫ prod.snd, ?_⟩, by rw [Category.id_comp, hb]⟩
    rw [← hb, Functor.map_comp, ← h, Category.assoc, hg₂]

variable {i} in
/-- If the restriction of a sieve on a compact object to a closed subscheme is covering, then
finitely many members of the sieve cover the restriction of the object. -/
theorem exists_finite_of_functorPushforward_mem {V : X.ProEt} [CompactSpace V.left] {R : Sieve V}
    (hR : R.functorPushforward (proEtBaseChange i) ∈ Scheme.ProEt.topology Z _) :
    ∃ (n : ℕ) (T : Fin n → X.ProEt) (f : ∀ k, T k ⟶ V), (∀ k, R (f k)) ∧
      (∀ k, CompactSpace (T k).left) ∧ ∀ x : ((proEtBaseChange i).obj V).left,
        ∃ k, x ∈ Set.range ((proEtBaseChange i).map (f k)).left := by
  let P : Presieve ((proEtBaseChange i).obj V) := fun W g ↦ ∃ (V' : X.ProEt) (f : V' ⟶ V)
    (h : W ⟶ (proEtBaseChange i).obj V'), CompactSpace V'.left ∧ R f ∧
      h ≫ (proEtBaseChange i).map f = g
  have hP : Sieve.generate P ∈ Scheme.ProEt.topology Z _ := by
    refine (Scheme.ProEt.topology Z).transitive hR _ ?_
    rintro W _ ⟨V', r, h, hr, rfl⟩
    refine mem_topology_of_forall_lift i h _ fun V'' _ f b hb ↦ ?_
    refine Sieve.le_generate P _ _ ⟨V'', f ≫ r, 𝟙 _, inferInstance, R.downward_closed hr f, ?_⟩
    rw [Category.id_comp, Functor.map_comp, ← hb, Category.assoc]
  have : CompactSpace ((proEtBaseChange i).obj V).left :=
    QuasiCompact.compactSpace_of_compactSpace (proEtBaseChangeFst i V)
  obtain ⟨n, T, g, hg, hg'⟩ := exists_finite_of_mem_topology hP
  have hg (k : Fin n) : ∃ (V' : X.ProEt) (f : V' ⟶ V) (h : T k ⟶ (proEtBaseChange i).obj V'),
      CompactSpace V'.left ∧ R f ∧ h ≫ (proEtBaseChange i).map f = g k := by
    obtain ⟨W, a, _, ⟨V', f, h, h₁, h₂, rfl⟩, h₃⟩ := hg k
    exact ⟨V', f, a ≫ h, h₁, h₂, by rw [Category.assoc, h₃]⟩
  choose V' f h hV' hf hg using hg
  refine ⟨n, V', f, hf, hV', fun x ↦ ?_⟩
  obtain ⟨k, y, rfl⟩ := hg' x
  refine ⟨k, (h k).left y, ?_⟩
  rw [← hg]
  rfl

omit [IsClosedImmersion i] in
/-- Base change commutes with the restriction of sieves. -/
theorem functorPushforward_pullback_mem {V V' : X.ProEt} (f : V' ⟶ V) {R : Sieve V}
    (hR : R.functorPushforward (proEtBaseChange i) ∈ Scheme.ProEt.topology Z _) :
    (R.pullback f).functorPushforward (proEtBaseChange i) ∈ Scheme.ProEt.topology Z _ := by
  refine (Scheme.ProEt.topology Z).superset_covering ?_
    ((Scheme.ProEt.topology Z).pullback_stable ((proEtBaseChange i).map f) hR)
  rintro W w ⟨T, r, h, hr, hw⟩
  have hP := (IsPullback.of_hasPullback r f).map (proEtBaseChange i)
  exact ⟨pullback r f, pullback.snd r f, hP.lift h w hw.symm, by
    rw [Sieve.pullback_apply, ← pullback.condition]
    exact R.downward_closed hr _, (hP.lift_snd _ _ _).symm⟩

set_option backward.isDefEq.respectTransparency false in
/-- Let `X` be the union of a closed subscheme `Z` and a retrocompact open subscheme `U`. A sieve in
the pro-étale site of `X` is covering if its restriction to `Z` is and it contains all morphisms
from schemes over `U`. -/
theorem mem_topology_of_functorPushforward_mem {U : X.Opens} [QuasiCompact U.ι]
    (hU : ∀ x : X, x ∈ U ∨ x ∈ Set.range i) {V : X.ProEt} {R : Sieve V}
    (hR : R.functorPushforward (proEtBaseChange i) ∈ Scheme.ProEt.topology Z _)
    (hR' : ∀ (V' : X.ProEt) (f : V' ⟶ V), (∀ y, (V'.hom : V'.left ⟶ X) y ∈ U) → R f) :
    R ∈ Scheme.ProEt.topology X V := by
  wlog hV : IsAffine V.left
  · choose W hW hxW _ using fun x : V.left ↦
      exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top x)
    refine (Scheme.ProEt.topology X).transitive (mem_topology_of_opens W (fun x ↦ ⟨x, hxW x⟩)
      (.ofArrows _ fun x ↦ proEtOpenι V (W x)) fun x ↦ Sieve.ofArrows_mk _ _ x) R ?_
    rintro Y _ ⟨_, a, _, ⟨x⟩, rfl⟩
    rw [Sieve.pullback_comp]
    refine (Scheme.ProEt.topology X).pullback_stable a (this i hU
      (functorPushforward_pullback_mem i _ hR) (fun V' f hf ↦ hR' V' _ hf) (hW x))
  obtain ⟨n, T, f, hf, hT, h⟩ := exists_finite_of_functorPushforward_mem hR
  let VU : X.ProEt := proEtOpen V ((V.hom : V.left ⟶ X) ⁻¹ᵁ U)
  let j : VU ⟶ V := proEtOpenι V _
  have : QuasiCompact j.left :=
    MorphismProperty.of_isPullback (isPullback_morphismRestrict (V.hom : V.left ⟶ X) U) ‹_›
  let T' (k : Option (Fin n)) : X.ProEt := k.elim VU T
  let f' (k : Option (Fin n)) : T' k ⟶ V := k.rec j f
  have (k : Option (Fin n)) : QuasiCompact (f' k).left := by
    cases k with
    | none => exact this
    | some k =>
      have := hT k
      exact inferInstanceAs (QuasiCompact (f k).left)
  refine (Scheme.ProEt.topology X).superset_covering ?_ (Precoverage.generate_mem_toGrothendieck
    (ofArrows_mem_precoverage_of_finite T' f' fun x ↦ ?_))
  · rw [Sieve.generate_le_iff]
    rintro _ _ ⟨k⟩
    cases k with
    | none => exact hR' VU j fun y ↦ y.2
    | some k => exact hf k
  · obtain hx | ⟨z, hz⟩ := hU ((V.hom : V.left ⟶ X) x)
    · exact ⟨none, ⟨x, hx⟩, rfl⟩
    · obtain ⟨y, hy, -⟩ := Scheme.Pullback.exists_preimage_pullback
        (f := (V.hom : V.left ⟶ X)) (g := i) x z hz.symm
      obtain ⟨k, q, rfl⟩ := h y
      refine ⟨some k, proEtBaseChangeFst i (T k) q, Eq.trans ?_ hy⟩
      exact congrArg (fun φ : ((proEtBaseChange i).obj (T k)).left ⟶ V.left ↦ φ q)
        (isPullback_proEtBaseChangeFst i (f k)).w.symm

end ComparisonTheorems.GeometricCanonicalBasis
