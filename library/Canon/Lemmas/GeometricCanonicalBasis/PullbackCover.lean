import Canon.Lemmas.GeometricCanonicalBasis.ProEtaleCover
import Canon.FurtherNotions.GeometricCanonicalBasis.AdicSheaf

/-!
# Coverings and base change

Let `f : Y ⟶ X` be a quasi-compact surjective morphism of schemes. A sieve on a weakly étale scheme
over `X` is covering if its base change to `Y` contains a covering sieve.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

section

variable {S : Scheme.{u}} {V : S.ProEt}

set_option backward.isDefEq.respectTransparency false in
/-- A covering sieve on a compact object contains a finite jointly surjective family of compact
objects. -/
theorem exists_finite_compactSpace_of_mem_topology [CompactSpace V.left] {R : Sieve V}
    (hR : R ∈ Scheme.ProEt.topology S V) :
    ∃ (n : ℕ) (T : Fin n → S.ProEt) (f : ∀ i, T i ⟶ V), (∀ i, R (f i)) ∧
      (∀ i, CompactSpace (T i).left) ∧ ∀ x : V.left, ∃ i, x ∈ Set.range (f i).left := by
  let R' : Sieve V :=
    { arrows := fun W f ↦ ∃ (T : S.ProEt) (g : W ⟶ T) (h : T ⟶ V),
        CompactSpace T.left ∧ R h ∧ g ≫ h = f
      downward_closed := by
        rintro W W' _ ⟨T, g, h, hT, hh, rfl⟩ k
        exact ⟨T, k ≫ g, h, hT, hh, Category.assoc _ _ _⟩ }
  have hR' : R' ∈ Scheme.ProEt.topology S V := by
    refine (Scheme.ProEt.topology S).transitive hR R' fun W f hf ↦
      mem_topology_of_forall_exists _ fun x ↦ ?_
    obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
    have hU' : CompactSpace (proEtOpen _ U).left := isCompact_iff_compactSpace.1 hU.isCompact
    exact ⟨U, 1, fun _ ↦ proEtOpen _ U, fun _ ↦ proEtOpenι _ U, hx, hU,
      fun _ ↦ ⟨_, 𝟙 _, _, hU', R.downward_closed hf _, Category.id_comp _⟩, fun _ ↦ hU',
      (Set.iUnion_const _).trans (Scheme.Opens.range_ι U)⟩
  obtain ⟨n, T, f, hf, h⟩ := exists_finite_of_mem_topology hR'
  choose T' g f' hT' hf' hg using hf
  refine ⟨n, T', f', hf', hT', fun x ↦ ?_⟩
  obtain ⟨i, y, rfl⟩ := h x
  exact ⟨i, (g i).left y, congrArg (fun k : T i ⟶ V ↦ k.left y) (hg i)⟩

end

variable {X Y : Scheme.{u}} {f : Y ⟶ X}

set_option backward.isDefEq.respectTransparency false in
instance [QuasiCompact f] (V : X.ProEt) : QuasiCompact (proEtBaseChangeFst f V) :=
  inferInstanceAs (QuasiCompact (pullback.fst V.hom f))

set_option backward.isDefEq.respectTransparency false in
instance [Surjective f] (V : X.ProEt) : Surjective (proEtBaseChangeFst f V) :=
  inferInstanceAs (Surjective (pullback.fst V.hom f))

set_option backward.isDefEq.respectTransparency false in
/-- A sieve on a weakly étale scheme over `X` is covering if its base change along a quasi-compact
surjective morphism contains a covering sieve. -/
theorem mem_topology_of_baseChange [QuasiCompact f] [Surjective f] {V : X.ProEt} {R : Sieve V}
    {S : Sieve ((proEtBaseChange f).obj V)} (hS : S ∈ Scheme.ProEt.topology Y _)
    (h : ∀ ⦃W : Y.ProEt⦄ (i : W ⟶ (proEtBaseChange f).obj V), S i →
      ∃ (U : X.ProEt) (k : U ⟶ V) (g : W ⟶ (proEtBaseChange f).obj U),
        g ≫ (proEtBaseChange f).map k = i ∧ R k) : R ∈ Scheme.ProEt.topology X V := by
  refine mem_topology_of_forall_exists _ fun x ↦ ?_
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let O := proEtBaseChangeFst f V ⁻¹ᵁ U
  have hO : CompactSpace (proEtOpen _ O).left := isCompact_iff_compactSpace.1
    ((proEtBaseChangeFst f V).isCompact_preimage hU.isCompact)
  obtain ⟨n, T, t, ht, hT, ht'⟩ := exists_finite_compactSpace_of_mem_topology
    ((Scheme.ProEt.topology Y).pullback_stable (proEtOpenι _ O) hS)
  choose W k g hg hk using fun i ↦ h _ (ht i)
  let a (i : Fin n) : (T i).left ⟶ (W i).left := (g i).left ≫ proEtBaseChangeFst f (W i)
  have ha (i : Fin n) (y : (T i).left) :
      (k i).left (a i y) = proEtBaseChangeFst f V ((proEtOpenι _ O).left ((t i).left y)) := by
    have h₁ : a i ≫ (k i).left = (t i ≫ proEtOpenι _ O).left ≫ proEtBaseChangeFst f V := by
      rw [← hg, Category.assoc, ← (isPullback_proEtBaseChangeFst f (k i)).w, ← Category.assoc]
      rfl
    exact congrArg (fun b : (T i).left ⟶ V.left ↦ b y) h₁
  have hC (i : Fin n) : ∃ C : (W i).left.Opens, IsCompact (C : Set (W i).left) ∧
      Set.range (a i) ⊆ C ∧ C ≤ (k i).left ⁻¹ᵁ U := by
    have := hT i
    obtain ⟨C, hC, hC', h₁, h₂⟩ := PrespectralSpace.exists_isCompact_and_isOpen_between
      (isCompact_range (a i).continuous) ((k i).left ⁻¹ᵁ U).2 (by
        rintro _ ⟨y, rfl⟩
        change (k i).left (a i y) ∈ U
        rw [ha]
        exact ((t i).left y).2)
    exact ⟨⟨C, hC'⟩, hC, h₁, h₂⟩
  choose C hC hC₁ hC₂ using hC
  refine ⟨U, n, fun i ↦ proEtOpen _ (C i), fun i ↦ proEtOpenι _ (C i) ≫ k i, hx, hU,
    fun i ↦ R.downward_closed (hk i) _, fun i ↦ isCompact_iff_compactSpace.1 (hC i),
    Set.Subset.antisymm (Set.iUnion_subset fun i ↦ ?_) fun z hz ↦ ?_⟩
  · rintro _ ⟨y, rfl⟩
    exact hC₂ i y.2
  · obtain ⟨y, rfl⟩ := (proEtBaseChangeFst f V).surjective z
    obtain ⟨i, w, hw⟩ := ht' ⟨y, hz⟩
    refine Set.mem_iUnion.2 ⟨i, ⟨a i w, hC₁ i ⟨w, rfl⟩⟩, ?_⟩
    refine (ha i w).trans ?_
    rw [hw]
    rfl

end ComparisonTheorems.GeometricCanonicalBasis
