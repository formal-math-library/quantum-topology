import Canon.Lemmas.GeometricCanonicalBasis.FlagMorphisms
import Canon.Lemmas.GeometricCanonicalBasis.FlagSchemeBasic

/-!
# Flags whose quotients are sorted by vertices

Let the type `ν` of the flags put each vertex of the graph in one quotient only. Then there is
exactly one flag of type `ν`. If the arrows go to later quotients, it is stable under every
representation, and if they go to earlier ones, it is stable under the zero representation only.

## Main results

* `isIso_flagMap_of_le`: the first case.
* `exists_iso_of_lt`: the second case.
-/

universe u

open CategoryTheory AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

namespace BundleFlag

variable {m n : ℕ} {μ : Fin m → ℕ} {T : Scheme.{u}}

/-- A flag with a single nonzero quotient is the whole bundle up to this quotient. -/
theorem sub_eq_top (hμ : ∀ r s, μ r ≠ 0 → μ s ≠ 0 → r = s) (V : BundleFlag n μ T) (t : T)
    {r : Fin (m + 1)} {s : Fin m} (hs : μ s ≠ 0) (h : r.1 ≤ s.1) : V.sub t r = ⊤ := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  have : {j : Σ r, Fin (μ r) | r.1 ≤ level j} = Set.univ :=
    Set.eq_univ_of_forall fun j => by
      obtain rfl := hμ j.1 s (fun h => (finCongr h j.2).elim0) hs
      exact h
  rw [hb, flagStep, this, Set.image_univ, b.span_eq]

/-- A flag is zero after the last nonzero quotient. -/
theorem sub_eq_bot (V : BundleFlag n μ T) (t : T) {r : Fin (m + 1)}
    (h : ∀ s : Fin m, r.1 ≤ s.1 → μ s = 0) : V.sub t r = ⊥ := by
  obtain ⟨b, hb⟩ := V.exists_basis_stalk t
  have : {j : Σ r, Fin (μ r) | r.1 ≤ level j} = ∅ :=
    Set.eq_empty_of_forall_notMem fun j hj => (finCongr (h j.1 hj) j.2).elim0
  rw [hb, flagStep, this, Set.image_empty, Submodule.span_empty]

/-- There is at most one flag with a single nonzero quotient. -/
theorem subsingleton (hμ : ∀ r s, μ r ≠ 0 → μ s ≠ 0 → r = s) :
    Subsingleton (BundleFlag n μ T) where
  allEq V W := by
    ext t r : 3
    by_cases h : ∃ s : Fin m, r.1 ≤ s.1 ∧ μ s ≠ 0
    · obtain ⟨s, h, hs⟩ := h
      rw [V.sub_eq_top hμ t hs h, W.sub_eq_top hμ t hs h]
    · push Not at h
      rw [V.sub_eq_bot t h, W.sub_eq_bot t h]

end BundleFlag

variable {I Ω : Type u} [Finite I] (out inn : Ω → I) (k : Type u) [Field k] {m : ℕ} {d : I → ℕ}
  {ν : Fin m → I → ℕ}

variable {out inn k} in
omit [Finite I] in
/-- If the arrows go to later quotients, the flag is stable under every representation. -/
theorem isStableFlag_of_le (hν : ∀ i r s, ν r i ≠ 0 → ν s i ≠ 0 → r = s)
    (h : ∀ a r s, ν r (out a) ≠ 0 → ν s (inn a) ≠ 0 → r ≤ s) {T : Scheme.{u}}
    (x : T ⟶ repSpace out inn k d) (V : ∀ i, BundleFlag (d i) (fun r => ν r i) T) :
    IsStableFlag x V := by
  intro t r a v hv
  by_cases h₁ : ∃ s : Fin m, r.1 ≤ s.1 ∧ ν s (out a) ≠ 0
  · obtain ⟨s, hrs, hs⟩ := h₁
    by_cases h₂ : ∃ s', ν s' (inn a) ≠ 0
    · obtain ⟨s', hs'⟩ := h₂
      rw [(V (inn a)).sub_eq_top (hν _) t hs' (hrs.trans (h a s s' hs hs'))]
      trivial
    · push Not at h₂
      have h₃ := ((V (inn a)).sub_eq_bot t (r := 0) fun s _ => h₂ s).symm.trans
        ((V (inn a)).sub_zero t)
      have := (Submodule.subsingleton_iff _).1 (subsingleton_of_bot_eq_top h₃)
      exact (congrArg (· ∈ (V (inn a)).sub t r) (Subsingleton.elim _ _)).mpr (zero_mem _)
  · push Not at h₁
    rw [(V (out a)).sub_eq_bot t h₁, Submodule.mem_bot] at hv
    rw [hv, Matrix.mulVec_zero]
    exact zero_mem _

/-- If the arrows go to later quotients, the flag is no further datum: the projection to the space
of representations is an isomorphism. -/
theorem isIso_flagMap_of_le (hd : ∀ i, ∑ r, ν r i = d i)
    (hν : ∀ i r s, ν r i ≠ 0 → ν s i ≠ 0 → r = s)
    (h : ∀ a r s, ν r (out a) ≠ 0 → ν s (inn a) ≠ 0 → r ≤ s) : IsIso (flagMap out inn k d ν) := by
  have V (i : I) := (nonempty_bundleFlag (hd i) (repSpace out inn k d)).some
  obtain ⟨f, hf, -⟩ := exists_hom_flagScheme (isStableFlag_of_le hν h (𝟙 _) V)
  refine ⟨f, (flagFamilyRepresentableBy out inn k d ν).homEquiv.injective
    (Subtype.ext (Prod.ext ?_ (funext fun i => (BundleFlag.subsingleton (hν i)).elim _ _))), hf⟩
  rw [← comp_flagMap, ← comp_flagMap, Category.assoc, hf, Category.comp_id, Category.id_comp]

omit [Finite I] in
/-- The space of representations of a finite quiver is Noetherian. -/
theorem isNoetherian_repSpace [Finite Ω] : IsNoetherian (repSpace out inn k d) :=
  { LocallyOfFiniteType.isLocallyNoetherian (repSpace out inn k d ↘ Spec (.of k)) with }

/-- The zero representation, as a point of the space of representations. -/
noncomputable def zeroSection : Spec (.of k) ⟶ repSpace out inn k d :=
  AffineSpace.homOfVector (𝟙 _) 0

variable {out inn k}

omit [Finite I] in
/-- The zero representation is a rational point. -/
theorem zeroSection_comp :
    zeroSection out inn k (d := d) ≫ repSpace out inn k d ↘ Spec (.of k) = 𝟙 _ :=
  AffineSpace.homOfVector_over _ _

omit [Finite I] in
/-- The matrices of the zero representation are zero over every base. -/
theorem pointMatrix_comp_zeroSection {T : Scheme.{u}} (f : T ⟶ Spec (.of k)) (a : Ω) :
    pointMatrix (f ≫ zeroSection out inn k (d := d)) a = 0 := by
  ext p q
  rw [pointMatrix_comp]
  exact (congrArg f.appTop (AffineSpace.homOfVector_appTop_coord _ _ _)).trans (map_zero _)

omit [Finite I] in
/-- If the arrows go to earlier quotients, the flag is stable under the zero representation only. -/
theorem pointMatrix_eq_zero (hd : ∀ i, ∑ r, ν r i = d i)
    (hν : ∀ i r s, ν r i ≠ 0 → ν s i ≠ 0 → r = s)
    (h : ∀ a r s, ν r (out a) ≠ 0 → ν s (inn a) ≠ 0 → s < r) {T : Scheme.{u}}
    {x : T ⟶ repSpace out inn k d} {V : ∀ i, BundleFlag (d i) (fun r => ν r i) T}
    (hx : IsStableFlag x V) (a : Ω) : pointMatrix x a = 0 := by
  ext p q
  refine section_ext fun t => ?_
  have hp : ∃ s, ν s (inn a) ≠ 0 := by
    by_contra! h'
    exact (finCongr ((hd (inn a)).symm.trans (Finset.sum_eq_zero fun s _ => h' s)) p).elim0
  have hq : ∃ s, ν s (out a) ≠ 0 := by
    by_contra! h'
    exact (finCongr ((hd (out a)).symm.trans (Finset.sum_eq_zero fun s _ => h' s)) q).elim0
  obtain ⟨s, hs⟩ := hp
  obtain ⟨r, hr⟩ := hq
  have h₁ := hx t r.castSucc a (Pi.single q 1) (by
    rw [(V (out a)).sub_eq_top (hν _) t hr le_rfl]
    trivial)
  rw [(V (inn a)).sub_eq_bot t, Submodule.mem_bot, Matrix.mulVec_single_one] at h₁
  · exact (congrFun h₁ p).trans (map_zero _).symm
  · intro s' hs'
    by_contra h'
    exact absurd (h a r s' hr h') (not_lt.2 hs')

/-- If the arrows go to earlier quotients, the variety of representations with a stable flag is a
point, and its projection to the space of representations is the zero representation. -/
theorem exists_iso_of_lt (hd : ∀ i, ∑ r, ν r i = d i)
    (hν : ∀ i r s, ν r i ≠ 0 → ν s i ≠ 0 → r = s)
    (h : ∀ a r s, ν r (out a) ≠ 0 → ν s (inn a) ≠ 0 → s < r) :
    ∃ e : Spec (.of k) ≅ flagScheme out inn k d ν,
      e.hom ≫ flagMap out inn k d ν = zeroSection out inn k := by
  have V (i : I) := (nonempty_bundleFlag (hd i) (Spec (.of k))).some
  obtain ⟨f, hf, -⟩ := exists_hom_flagScheme (out := out) (inn := inn)
    (x := zeroSection out inn k) (V := V) fun t r a v _ => by
      rw [← Category.id_comp (zeroSection out inn k), pointMatrix_comp_zeroSection,
        Matrix.map_zero _ (map_zero _), Matrix.zero_mulVec]
      exact zero_mem _
  let g := flagMap out inn k d ν ≫ repSpace out inn k d ↘ Spec (.of k)
  refine ⟨⟨f, g, ?_, ?_⟩, hf⟩
  · rw [← zeroSection_comp (out := out) (inn := inn) (d := d), ← hf, Category.assoc]
  · refine (flagFamilyRepresentableBy out inn k d ν).homEquiv.injective
      (Subtype.ext (Prod.ext ?_ (funext fun i => (BundleFlag.subsingleton (hν i)).elim _ _)))
    rw [← comp_flagMap, ← comp_flagMap, Category.assoc, hf, Category.id_comp]
    refine hom_repSpace_ext ?_ fun a => ?_
    · rw [Category.assoc, zeroSection_comp, Category.comp_id]
    · rw [pointMatrix_comp_zeroSection]
      exact (pointMatrix_eq_zero hd hν h
        ((flagFamilyRepresentableBy out inn k d ν).homEquiv (𝟙 _)).2 a).symm

end ComparisonTheorems.GeometricCanonicalBasis
