import Canon.Lemmas.ClassicalLanglands.DetCohomology.Trivialised.PointCurve
import Canon.Lemmas.LanglandsStatement.Whittaker.ClassValues
import Canon.Lemmas.LanglandsStatement.Whittaker.LogDifferential
import Canon.Lemmas.LanglandsStatement.Whittaker.RhoIdentification

/-!
# The extension character is the character of isomorphisms

Let the line `L_α` of a simple root be identified with the canonical bundle `ω`. The class of a
point of `Bun_{N,F}` is the value of the trace with the value one at `dt / t`, on any two charts. So
the sums of classes are the characters of isomorphisms `L_α ≅ ω`. The extension character of
`Bun_{N,ρ(ω)}` is one of them.

## Main definitions and results

* `LanglandsStatement.existsUnique_isExtensionClass`: a point has one class.
* `LanglandsStatement.IsRootCharacter`: the sums of classes, for torus bundles whose lines `L_α` are
  isomorphic to `ω`.
* `LanglandsStatement.isRootCharacter_iff`: sums of classes in terms of traces.
* `LanglandsStatement.exists_isExtensionCharacter`: the character of `Bun_{N,ρ(ω)}`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra PositiveGradedBialgebra
open AlgebraicGeometry.Scheme.Modules (sectionRes tensorObj scaleIso)
open scoped TensorProduct

namespace LanglandsStatement

variable {k : Type u} [Field k] [IsAlgClosed k] {C : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve C.hom] {x : C.left} {U V : C.left.Opens}
  {c : Γ(Scheme.canonicalBundle C.hom, U ⊓ V)} [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (hG : IsReductive k H) {P : Pinning k H X}
  {F : SchemeTorsor P.toBorelTorus.torusGroup C} {α : X} {ξ a : H ⧸ P.borel}

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- Only simple roots have coordinates. -/
theorem IsSimpleRootCoordinate.mem_simpleRoots
    (h : IsSimpleRootCoordinate P α ξ a) : α ∈ P.simpleRoots := by
  rw [← P.rootVector_ne_zero_iff]
  intro h0
  obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective a
  have h1 := h.coordinate_rootVector b hb
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

variable {κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom}
  {A : BunUnipotentPoint P.toBorelTorus C F} {s s' : A.borel.algebra}

include hG in
/-- **The class of a point is the trace of its crossed functions** on all charts. -/
theorem IsExtensionClass.hasClassValue (hs : IsExtensionClass P κ A s)
    (h : IsLogDifferential x U V c) {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k}
    (ht : IsCechTrace U V t) (hc : t c = 1) (ha : IsSimpleRootCoordinate P α ξ a) :
    HasClassValue ξ a U V (fun z ↦ t (κ.hom.app _ z)) A s := by
  classical
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  have : C.left.IsSeparated := ⟨by rw [← Limits.terminal.comp_from C.hom]; infer_instance⟩
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨ξ', a', y, U', V', c', f, g, ha', hc', hf, hg, e⟩ := hs
  obtain ⟨_, b, hb, r, hr, rfl⟩ := exists_isSimpleRootCoordinate P hG ha.mem_simpleRoots
  obtain ⟨rfl, rfl⟩ := hb.unique hG ha.mem_simpleRoots ha
  obtain ⟨rfl, rfl⟩ := hb.unique hG ha.mem_simpleRoots ha'
  obtain ⟨W, hW, hyW, hWV⟩ := exists_isAffineOpen_mem_and_subset hc'.2.1
  have hc₁ := hc'.res hyW hWV
  have hcov := hc₁.sup_eq_top
  obtain ⟨t', ht', hl⟩ := ht.exists_forall_eq hc'.isAffineOpen hW hcov
  have h1 : t' (sectionRes _ (inf_le_inf_left U' hWV) c') = 1 := (h.trace_eq hc₁ ht ht' hl).trans hc
  have hs' : HasClassValue (r (AddMonoidAlgebra.single α 1)) b U' W
      (fun z ↦ t' (κ.hom.app _ z)) A s := by
    refine ⟨f, totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A hWV) g, 1,
      fun _ ↦ sectionRes _ (inf_le_inf_left U' hWV) (κ.inv.app _ c'), fun _ ↦ s, hf,
      SchemeTorsor.IsCrossed.res (preimageOpen_mono A hWV) hg, ?_, ?_⟩
    · have e' := congrArg
        (totalRes _ A.borel.torsor.proj.left (preimageOpen_mono A (inf_le_inf_left U' hWV))) e
      rw [map_sub, totalRes_totalRes A inf_le_left (inf_le_inf_left U' hWV),
        totalRes_totalRes A inf_le_right (inf_le_inf_left U' hWV)] at e'
      rw [totalRes_totalRes A hWV inf_le_right, Fin.sum_univ_one]
      exact e'.trans (totalRes_scaledFunction A s (inf_le_inf_left U' hWV) _)
    · have e' : κ.hom.app _ (sectionRes _ (inf_le_inf_left U' hWV) (κ.inv.app _ c')) =
          sectionRes _ (inf_le_inf_left U' hWV) c' := by
        rw [← Scheme.Modules.app_sectionRes]
        exact congrArg (fun φ : Scheme.canonicalBundle C.hom ⟶ _ ↦ φ.app _ _) κ.inv_hom_id
      rw [Fin.sum_univ_one]
      exact (one_smul k s).symm.trans (congrArg (· • s) (h1.symm.trans (congrArg t' e'.symm)))
  exact hs'.of_haveSameClass hinj hr hcov ht.isAffineOpen₀ ht.isAffineOpen₁ ht.sup_eq_top
    fun d d' hd ↦ (hl _ _ (hd.symm.map κ.hom)).symm

omit [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The crossed functions of a point with trace `s` differ by `s κ⁻¹ c` if `c` has the trace one. -/
theorem HasClassValue.hasClass_inv {r : AddMonoidAlgebra k X →ₐc[k] H ⧸ P.borel}
    (hinj : Function.Injective P.productHom) (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k} (ht : IsCechTrace U V t) (hc : t c = 1)
    (hs : HasClassValue (r (AddMonoidAlgebra.single α 1)) a U V (fun z ↦ t (κ.hom.app _ z)) A s) :
    HasClass (r (AddMonoidAlgebra.single α 1)) a U V (κ.inv.app _ c) A s :=
  hs.hasClass hinj hr fun z ↦ by
    let β : k → Γ(C.left, U ⊓ V) := algebraMap k (overSections C.hom (U ⊓ V))
    have h0 : t (κ.hom.app _ z - β (t (κ.hom.app _ z)) • c) = 0 := by
      refine (eq_sub_of_add_eq ((ht.map_add _ _).symm.trans
        (congrArg t (sub_add_cancel _ _)))).trans ?_
      rw [ht.map_smul, hc, mul_one, sub_self]
    obtain ⟨p, q, hpq⟩ := (ht.eq_zero_iff _).1 h0
    refine ⟨κ.inv.app _ p, κ.inv.app _ q, ?_⟩
    rw [← Scheme.Modules.app_sectionRes, ← Scheme.Modules.app_sectionRes, ← _root_.map_sub, hpq,
      _root_.map_sub, Scheme.Modules.Hom.app_smul]
    exact congrArg (· - _) (congrArg (fun φ : _ ⟶ F.associatedBundle (FDComod.character k α) ↦
      φ.app _ z) κ.hom_inv_id)

include hG in
/-- **The trace of the crossed functions of a point is its class.** -/
theorem IsExtensionClass.of_hasClassValue (h : IsLogDifferential x U V c)
    {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k} (ht : IsCechTrace U V t) (hc : t c = 1)
    (ha : IsSimpleRootCoordinate P α ξ a)
    (hs : HasClassValue ξ a U V (fun z ↦ t (κ.hom.app _ z)) A s) : IsExtensionClass P κ A s := by
  obtain ⟨_, b, hb, r, hr, rfl⟩ := exists_isSimpleRootCoordinate P hG ha.mem_simpleRoots
  obtain ⟨rfl, rfl⟩ := hb.unique hG ha.mem_simpleRoots ha
  obtain ⟨f, g, hf, hg, e⟩ :=
    hs.hasClass_inv (P.productHom_injective (P.injective_torus_radical hG)) hr ht hc
  exact ⟨_, _, x, U, V, c, f, g, hb, h, hf, hg, e⟩

include hG in
/-- **A trace has one value at the class of a point**, on any two charts. -/
theorem IsCechTrace.existsUnique_hasClassValue
    {t : Γ(Scheme.canonicalBundle C.hom, U ⊓ V) → k} (ht : IsCechTrace U V t)
    (φ : F.associatedBundle (FDComod.character k α) ⟶ Scheme.canonicalBundle C.hom)
    (ha : IsSimpleRootCoordinate P α ξ a) (A : BunUnipotentPoint P.toBorelTorus C F) :
    ∃! s, HasClassValue ξ a U V (fun c ↦ t (φ.app _ c)) A s := by
  classical
  have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
  obtain ⟨deg, hA, -⟩ := P.toBorelTorus.exists_isPositiveGrading_radical hG
  have hinj := P.productHom_injective (P.injective_torus_radical hG)
  obtain ⟨_, b, hb, r, hr, rfl⟩ := exists_isSimpleRootCoordinate P hG ha.mem_simpleRoots
  obtain ⟨rfl, rfl⟩ := hb.unique hG ha.mem_simpleRoots ha
  let _ : RightActObj (SplitTorus.scheme k X) F.tot :=
    { act := F.act, act_one := F.action.act_one_point, act_mul := F.action.act_mul }
  have := F.flat
  have := F.surjective
  have := F.locallyOfFinitePresentation
  obtain ⟨V₀, V₁, h₀, h₁, σ₀, σ₁, hσ₀, hσ₁, hcov, h₀₁, -⟩ :=
    SplitTorus.exists_twoCharts (C := C) (M := X) (π := F.proj) F.isPullback
  obtain ⟨t', ht', hl⟩ := ht.exists_forall_eq h₀ h₁ hcov
  obtain ⟨s, hs, huniq⟩ := existsUnique_hasClassValue (l := fun c ↦ t' (φ.app _ c)) hA hinj hr
    hb.comul_coordinate h₀ h₁ h₀₁ (σ₀ := SplitTorus.openToChart h₀ ≫ σ₀)
    (by rw [Category.assoc, hσ₀, SplitTorus.openToChart_chartι])
    (σ₁ := SplitTorus.openToChart h₁ ≫ σ₁)
    (by rw [Category.assoc, hσ₁, SplitTorus.openToChart_chartι])
    (fun x y ↦ by rw [_root_.map_add, ht'.map_add])
    (fun b x ↦ by rw [Scheme.Modules.Hom.app_smul, ht'.map_smul])
    (fun p q ↦ (ht'.eq_zero_iff _).2 ⟨φ.app V₀ p, φ.app V₁ q, by
      rw [map_sub, Scheme.Modules.app_sectionRes, Scheme.Modules.app_sectionRes]⟩) A
  exact ⟨s, hs.of_haveSameClass hinj hr hcov ht.isAffineOpen₀ ht.isAffineOpen₁ ht.sup_eq_top
    fun c c' hc ↦ (hl _ _ (hc.symm.map φ)).symm, fun s' hs' ↦ huniq _ (hs'.of_haveSameClass hinj hr
      ht.sup_eq_top h₀ h₁ hcov fun c c' hc ↦ hl _ _ (hc.map φ))⟩

include hG in
/-- **A point has one class** at every simple root whose line is identified with the canonical
bundle. -/
theorem existsUnique_isExtensionClass (hα : α ∈ P.simpleRoots)
    (κ : F.associatedBundle (FDComod.character k α) ≅ Scheme.canonicalBundle C.hom)
    (A : BunUnipotentPoint P.toBorelTorus C F) : ∃! s, IsExtensionClass P κ A s := by
  obtain ⟨ξ, a, ha, -⟩ := exists_isSimpleRootCoordinate P hG hα
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  obtain ⟨s, hs, huniq⟩ := ht.existsUnique_hasClassValue hG κ.hom ha A
  exact ⟨s, .of_hasClassValue hG h ht hc ha hs, fun s' hs' ↦
    huniq s' (hs'.hasClassValue hG h ht hc ha)⟩

variable (P F) in
/-- A map from `Bun_{N,F}` to the affine line is a root character if its value at every point is the
sum of the classes of the point, for some isomorphisms of the lines of the simple roots with the
canonical bundle. -/
def IsRootCharacter (χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
    (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory) : Prop :=
  ∃ κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom,
    ∀ A : BunUnipotentPoint P.toBorelTorus C F, ∃ r : P.simpleRoots → A.borel.algebra,
      (∀ α, IsExtensionClass P (κ α) A (r α)) ∧ lineValue χ A = ∑ᶠ α, r α

variable {χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
  (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory}

omit [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] in
/-- The extension character is a root character. -/
theorem IsExtensionCharacter.isRootCharacter (h : IsExtensionCharacter P F χ) :
    IsRootCharacter P F χ :=
  let ⟨_, κ, _, h⟩ := h
  ⟨κ, h⟩

include hG in
/-- **The characters given by classes are those of isomorphisms** `L_α ≅ ω`. -/
theorem isRootCharacter_iff : IsRootCharacter P F χ ↔ ∃ κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom,
      IsCharacterOf P (fun α ↦ (κ α).hom) χ := by
  obtain ⟨x, U, V, c, hV, h⟩ := exists_isLogDifferential_isAffineOpen C
  obtain ⟨t, ht, hc⟩ := h.exists_isCechTrace hV
  choose ξ a ha r hr hξ using fun α : P.simpleRoots ↦ exists_isSimpleRootCoordinate P hG α.2
  refine ⟨fun ⟨κ, hκ⟩ ↦ ?_, fun ⟨κ, hκ⟩ ↦ ?_⟩
  · choose s hs hsum using hκ
    exact ⟨κ, U, V, t, ht, fun α A ↦ s A α, fun α ↦ ⟨ξ α, a α, ha α, fun A ↦
      (hs A α).hasClassValue hG h ht hc (ha α)⟩, hsum⟩
  · obtain ⟨t', ht', s, hs, hsum⟩ := hκ.exists_isCharacterOn hG h.isAffineOpen hV h.sup_eq_top
    have : AlgebraicGeometry.IsIntegral C.left := CurveBridge.isIntegral C.hom
    have := h.nonempty
    let b : k →+* Γ(C.left, ⊤) := algebraMap k (overSections C.hom ⊤)
    refine ⟨fun α ↦ κ α ≪≫ scaleIso _ (b (t' c)) (b (t' c)⁻¹)
      (by rw [← map_mul, mul_inv_cancel₀ (ht'.ne_zero h), map_one]),
        fun A ↦ ⟨fun α ↦ s α A, fun α ↦ ?_, hsum A⟩⟩
    obtain ⟨ξ, a, ha, hs⟩ := hs α
    refine .of_hasClassValue hG h ht hc ha ((congrArg (HasClassValue ξ a U V · A (s α A))
      (funext fun z ↦ ?_)).mpr (hs A))
    refine (ht.app_scale (t' c) ((κ α).hom.app _ z)).trans ?_
    rw [ht.eq_mul_placeResidue h, hc, one_mul]
    exact (ht'.eq_mul_placeResidue h _).symm

include hG in
/-- **The sums of classes are characters**, for all isomorphisms of the lines of the simple roots. -/
theorem exists_lineValue_eq_classes (κ : ∀ α : P.simpleRoots,
      F.associatedBundle (FDComod.character k α.1) ≅ Scheme.canonicalBundle C.hom) :
    ∃ χ : (bunUnipotentStack P.toBorelTorus C F).toBasedCategory ⥤ᵇ
        (DerivedGeometry.ClassicalPrestack.affineLine k).toBasedCategory,
      ∀ A : BunUnipotentPoint P.toBorelTorus C F, ∃ r : P.simpleRoots → A.borel.algebra,
        (∀ α, IsExtensionClass P (κ α) A (r α)) ∧ lineValue χ A = ∑ᶠ α, r α := by
  choose s hs huniq using fun α : P.simpleRoots ↦ existsUnique_isExtensionClass hG α.2 (κ α)
  obtain ⟨χ, hχ⟩ := exists_lineValue_eq_finsum hG P s fun α A A' m ↦ by
    obtain ⟨ξ, a, x, U, V, c, f, g, ha, hc, h⟩ := hs α A
    obtain ⟨f', g', h'⟩ := HasClass.map m ⟨f, g, h⟩
    exact huniq α A' _ ⟨ξ, a, x, U, V, c, f', g', ha, hc, h'⟩
  exact ⟨χ, fun A ↦ ⟨fun α ↦ s α A, fun α ↦ hs α A, hχ A⟩⟩

include hG in
/-- **The character of `Bun_{N,ρ(ω)}` exists.** -/
theorem exists_isExtensionCharacter (P : Pinning k H X) (θ : C.left.Modules)
    (hθω : Nonempty (tensorObj θ θ ≅ Scheme.canonicalBundle C.hom))
    (F : SchemeTorsor P.toBorelTorus.torusGroup C) (hF : IsRhoTorsor P.toBorelTorus θ F) :
    ∃ χ, IsExtensionCharacter P F χ := by
  have h := hF.nonempty_sigma_rhoIdentification hθω
  choose κ hκ _ using fun α : P.simpleRoots ↦
    (rhoIdentification P.toBorelTorus F).existsUnique_isRootIso hG α.2
  obtain ⟨χ, hχ⟩ := exists_lineValue_eq_classes hG κ
  exact ⟨χ, h, κ, hκ, hχ⟩

end LanglandsStatement

end
