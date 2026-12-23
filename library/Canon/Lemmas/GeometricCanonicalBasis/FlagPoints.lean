import Canon.Lemmas.GeometricCanonicalBasis.AdaptedBasis
import Canon.Lemmas.GeometricCanonicalBasis.FlagSheaf

/-!
# Representations with a stable flag over a field

Over the spectrum of a field `K` a partial flag of subbundles is a flag of subspaces of `K ^ n`, and
a family of representations of a graph is a family of matrices; stability is that of the subspaces.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace ComparisonTheorems.GeometricCanonicalBasis

variable (K : Type u) [Field K]

/-- The homomorphism from a field to the stalk of its spectrum. -/
noncomputable def fieldToStalk (t : Spec (.of K)) : K →+* (Spec (.of K)).presheaf.stalk t :=
  ((Scheme.ΓSpecIso (.of K)).inv ≫ (Spec (.of K)).presheaf.germ ⊤ t trivial).hom

/-- A nonempty open subset of the spectrum of a field is the whole spectrum. -/
theorem opens_eq_top_of_mem {U : (Spec (.of K)).Opens} {t : Spec (.of K)} (ht : t ∈ U) : U = ⊤ :=
  TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun s => by
    have : Subsingleton (PrimeSpectrum K) := inferInstance
    exact (this.elim t s) ▸ ht)

/-- The stalk of the spectrum of a field is the field. -/
theorem fieldToStalk_bijective (t : Spec (.of K)) : Function.Bijective (fieldToStalk K t) := by
  refine ⟨(fieldToStalk K t).injective, fun s => ?_⟩
  obtain ⟨U, hU, s, rfl⟩ := (Spec (.of K)).presheaf.exists_germ_eq s
  obtain rfl := opens_eq_top_of_mem K hU
  refine ⟨(Scheme.ΓSpecIso (.of K)).hom s, ?_⟩
  simp [fieldToStalk]

variable {K} {m n : ℕ} {μ : Fin m → ℕ}

/-- The image of a vector in the stalk lies in the span of the image of `W` if and only if the
vector lies in `W`. -/
theorem fieldToStalk_comp_mem_iff {t : Spec (.of K)} {W : Submodule K (Fin n → K)} {v : Fin n → K} :
    fieldToStalk K t ∘ v ∈ Submodule.span ((Spec (.of K)).presheaf.stalk t)
      ((fieldToStalk K t ∘ ·) '' (W : Set (Fin n → K))) ↔ v ∈ W :=
  (comp_mem_span_image_iff (fieldToStalk_bijective K t) _ v).trans (by rw [Submodule.span_eq])

/-- The flag of subspaces of a partial flag over a field. -/
def BundleFlag.fieldSteps (V : BundleFlag n μ (Spec (.of K))) (r : Fin (m + 1)) :
    Submodule K (Fin n → K) where
  carrier := {v | ∀ t, fieldToStalk K t ∘ v ∈ V.sub t r}
  add_mem' {v w} hv hw t := by
    rw [show fieldToStalk K t ∘ (v + w) = fieldToStalk K t ∘ v + fieldToStalk K t ∘ w from
      funext fun _ => map_add _ _ _]
    exact add_mem (hv t) (hw t)
  zero_mem' t := by
    rw [show fieldToStalk K t ∘ (0 : Fin n → K) = 0 from funext fun _ => map_zero _]
    exact zero_mem _
  smul_mem' c v hv t := by
    rw [show fieldToStalk K t ∘ (c • v) = fieldToStalk K t c • fieldToStalk K t ∘ v from
      funext fun _ => map_mul _ _ _]
    exact Submodule.smul_mem _ _ (hv t)

/-- A vector lies in a step of the flag of subspaces if and only if its image in the stalk lies in
this step of the partial flag. -/
theorem BundleFlag.comp_mem_sub_iff (V : BundleFlag n μ (Spec (.of K))) (t : Spec (.of K))
    (r : Fin (m + 1)) (v : Fin n → K) : fieldToStalk K t ∘ v ∈ V.sub t r ↔ v ∈ V.fieldSteps r := by
  refine ⟨fun h t' => ?_, fun h => h t⟩
  have : Subsingleton (PrimeSpectrum K) := inferInstance
  obtain rfl : t = t' := this.elim t t'
  exact h

/-- The subspaces of a partial flag of type `μ` over a field form a flag of type `μ`. -/
theorem BundleFlag.isFlagOfType_fieldSteps (V : BundleFlag n μ (Spec (.of K))) :
    IsFlagOfType μ V.fieldSteps := by
  let t : Spec (.of K) := (default : PrimeSpectrum K)
  obtain ⟨U, hU, b, hb⟩ := V.exists_basis t
  obtain rfl := opens_eq_top_of_mem K hU
  obtain ⟨b', hb'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of K)).hom.hom b
  convert isFlagOfType_of_basis b' using 1
  ext r v
  rw [← V.comp_mem_sub_iff t, hb t hU,
    ← comp_mem_span_image_iff (fieldToStalk_bijective K t), Set.image_image]
  have key (j) : fieldToStalk K t ∘ b' j = (Spec (.of K)).presheaf.germ ⊤ t hU ∘ b j := by
    ext a
    simp [hb', fieldToStalk]
  simp only [key]

/-- A flag of subspaces gives a partial flag over the field. -/
theorem IsFlagOfType.exists_bundleFlag {F : Fin (m + 1) → Submodule K (Fin n → K)}
    (hF : IsFlagOfType μ F) : ∃ V : BundleFlag n μ (Spec (.of K)), V.fieldSteps = F := by
  obtain ⟨b, hb⟩ := hF.exists_basis
  obtain ⟨b', hb'⟩ := exists_basis_comp (Scheme.ΓSpecIso (.of K)).inv.hom b
  refine ⟨⟨fun t r => Submodule.span _ ((fieldToStalk K t ∘ ·) '' (F r : Set (Fin n → K))),
    fun t => ⟨⊤, trivial, b', fun s hs r => ?_⟩⟩, ?_⟩
  · rw [hb, span_comp_image_span, Set.image_image]
    congr 2
    ext j a
    simp [hb', fieldToStalk]
  · ext r v
    rw [← BundleFlag.comp_mem_sub_iff _ (default : PrimeSpectrum K)]
    exact fieldToStalk_comp_mem_iff

/-- Partial flags over a field with the same subspaces are equal. -/
theorem BundleFlag.ext_fieldSteps {V V' : BundleFlag n μ (Spec (.of K))}
    (h : V.fieldSteps = V'.fieldSteps) : V = V' := by
  ext t r w
  obtain ⟨v, rfl⟩ := (fieldToStalk_bijective K t).2.comp_left w
  rw [comp_mem_sub_iff, comp_mem_sub_iff, h]

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {d : I → ℕ} {ν : Fin m → I → ℕ}

/-- The matrix of an arrow in a representation over a field. -/
noncomputable def fieldMatrix (x : Spec (.of K) ⟶ repSpace out inn k d) (h : Ω) :
    Matrix (Fin (d (inn h))) (Fin (d (out h))) K :=
  (pointMatrix x h).map (Scheme.ΓSpecIso (.of K)).hom

/-- The matrix of an arrow acts on vectors with entries in the stalk as it does over the field. -/
theorem mulVec_fieldToStalk (x : Spec (.of K) ⟶ repSpace out inn k d) (h : Ω) (t : Spec (.of K))
    (v : Fin (d (out h)) → K) :
    ((pointMatrix x h).map ((Spec (.of K)).presheaf.germ ⊤ t trivial)).mulVec
      (fieldToStalk K t ∘ v) = fieldToStalk K t ∘ (fieldMatrix x h).mulVec v := by
  have : (pointMatrix x h).map ((Spec (.of K)).presheaf.germ ⊤ t trivial) =
      (fieldMatrix x h).map (fieldToStalk K t) := by
    ext a b
    simp [fieldMatrix, fieldToStalk]
  rw [this]
  exact (funext (RingHom.map_mulVec (fieldToStalk K t) _ _)).symm

/-- A partial flag over a field is stable if and only if the matrices of all arrows map its
subspaces into one another. -/
theorem isStableFlag_iff_fieldSteps {x : Spec (.of K) ⟶ repSpace out inn k d}
    {V : ∀ i, BundleFlag (d i) (fun r => ν r i) (Spec (.of K))} :
    IsStableFlag x V ↔ ∀ (r : Fin (m + 1)) (h : Ω), ∀ v ∈ (V (out h)).fieldSteps r,
      (fieldMatrix x h).mulVec v ∈ (V (inn h)).fieldSteps r := by
  constructor
  · intro hV r h v hv t
    rw [← mulVec_fieldToStalk]
    exact hV t r h _ (hv t)
  · intro hV t r h w hw
    obtain ⟨v, rfl⟩ := (fieldToStalk_bijective K t).2.comp_left w
    rw [BundleFlag.comp_mem_sub_iff] at hw
    exact mulVec_fieldToStalk x h t v ▸ hV r h v hw t

/-- A representation over a field has a stable flag of subbundles of type `ν` if and only if its
matrices preserve a flag of graded subspaces of this type. -/
theorem exists_isStableFlag_iff {x : Spec (.of K) ⟶ repSpace out inn k d} :
    (∃ V : ∀ i, BundleFlag (d i) (fun r => ν r i) (Spec (.of K)), IsStableFlag x V) ↔
      ∃ F : ∀ i, Fin (m + 1) → Submodule K (Fin (d i) → K),
        (∀ i, IsFlagOfType (fun r => ν r i) (F i)) ∧
          ∀ r h, ∀ v ∈ F (out h) r, (fieldMatrix x h).mulVec v ∈ F (inn h) r := by
  refine ⟨fun ⟨V, hV⟩ => ⟨fun i => (V i).fieldSteps, fun i => (V i).isFlagOfType_fieldSteps,
    isStableFlag_iff_fieldSteps.1 hV⟩, fun ⟨F, hF, hx⟩ => ?_⟩
  choose V hV using fun i => (hF i).exists_bundleFlag
  obtain rfl : (fun i => (V i).fieldSteps) = F := funext hV
  exact ⟨V, isStableFlag_iff_fieldSteps.2 hx⟩

/-- Each family of matrices over a field is that of exactly one representation over the given point
of the base. -/
theorem existsUnique_fieldMatrix (s : Spec (.of K) ⟶ Spec (.of k))
    (B : ∀ h, Matrix (Fin (d (inn h))) (Fin (d (out h))) K) :
    ∃! x : Spec (.of K) ⟶ repSpace out inn k d,
      x ≫ (repSpace out inn k d ↘ Spec (.of k)) = s ∧ fieldMatrix x = B := by
  refine ⟨AffineSpace.homOfVector s fun a => (Scheme.ΓSpecIso (.of K)).inv (B a.1 a.2.1 a.2.2),
    ⟨AffineSpace.homOfVector_over _ _, ?_⟩, fun x ⟨hx, hB⟩ => AffineSpace.hom_ext ?_ ?_⟩
  · ext h a b
    simp [fieldMatrix, pointMatrix, AffineSpace.homOfVector_appTop_coord]
  · rw [hx, AffineSpace.homOfVector_over]
  · rintro ⟨h, a, b⟩
    rw [AffineSpace.homOfVector_appTop_coord, ← hB]
    simp [fieldMatrix, pointMatrix]

end ComparisonTheorems.GeometricCanonicalBasis
