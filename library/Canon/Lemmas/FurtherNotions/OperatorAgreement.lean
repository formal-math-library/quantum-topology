/-
The operator form of the quantum representation as conjugation on the space of a splitting.
-/
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.QuantumRep.HeegaardOperators
import Canon.Lemmas.QuantumRep.LaurentOperator
import Canon.Lemmas.WRT.CliffordSpan
import Canon.Lemmas.WRT.SkeinImplementer
import Canon.WRT.QuantumRepresentation

/-!
# The quantum representation on operators and on the space of a splitting

Let `s` be a Heegaard splitting of the 3-sphere along a closed surface `F` and `V` the vector space
`WRT.BHMVSpace s ℂ A` of the theory.  Sending the class of a framed link of `F × ℝ` to its operator
on `V` gives a linear map `Φ` from `QuantumRep.OperatorSpace` to the endomorphisms of `V`, and
`QuantumRep.rep` moves classes of links.  So an automorphism `T` of `V` which carries the operator
of every link to the operator of its image under a diffeomorphism `f` turns `QuantumRep.rep` of the
class of `f` into the conjugation by `T`.

Where `Φ` is bijective such a `T` exists for every mapping class and is unique up to a scalar, by
the theorem of Skolem and Noether, as `QuantumRep.rep` respects the product of operators.

## Main results

* `FurtherNotions.apply_rep_eq_conj`: conjugation by an implementer.
* `FurtherNotions.comp_skeinOperator_of_extension`: a diffeomorphism that extends over the first
  handlebody is implemented by moving the links of the handlebody.
* `FurtherNotions.exists_linearEquiv_end`: the bijective case.
* `FurtherNotions.mem_radical_of_isSimpleRing`: where the quotient of the skein algebra by its radical
  is a simple ring, `Φ` is injective.
* `FurtherNotions.span_eq_top_and_mem_radical_torus`: the Clifford torus at the first level of the
  `SU(2)` theory, a primitive twelfth root of unity, is a bijective case.
-/

open Set Function
open scoped Manifold ContDiff
open Skein QuantumRep

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : Manifold.Orientation I F} {g : ℕ}

include o in
/-- A framed link of the thickened surface without marked points, seen in the thickened surface. -/
theorem exists_coe_eq_shadow
    (K : FramedLink (I.prod 𝓘(ℝ, ℝ)) (punctured (∅ : Set F) × ℝ)) :
    ∃ L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ), (L : Set (F × ℝ)) = shadow K :=
  ⟨K.map (Prod.map Subtype.val id),
    FramedLink.coe_map (contMDiff_subtype_val.prodMap contMDiff_id)
      (Subtype.val_injective.prodMap injective_id)
      (preserves_prodMap_id_of_contMDiff contMDiff_subtype_val
        (WRT.HeegaardSplitting.preserves_val_punctured_empty (oF := o))) K⟩

variable (s : WRT.HeegaardSplitting o g) {A : ℂˣ}
  {c : ConnectedComponents (I.boundary F) → ℕ} {d : F → ℕ}

/-- **Conjugation by an implementer.**  Let `Φ` send the class of every framed link to its operator
on the space of the splitting, and let the automorphism `T` carry the operator of every framed link
to that of its image under `f × id`.  Then `Φ` carries the quantum representation of the class of
`f` to the conjugation by `T`. -/
theorem apply_rep_eq_conj
    {Φ : OperatorSpace o ∅ A c d →ₗ[ℂ] Module.End ℂ (WRT.BHMVSpace s ℂ A)}
    (hΦ : ∀ K (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)), (L : Set (F × ℝ)) = shadow K →
      Φ (OperatorSpace.mk o ∅ A c d K) =
        WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L))
    {f : Surface.diffeoGroup o (∅ : Set F)} {T : WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A}
    (hT : ∀ L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
        T.toLinearMap ∘ₗ WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L) =
          WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L') ∘ₗ T.toLinearMap)
    (hd : PreservesColours d (QuotientGroup.mk f : Surface.Mod o (∅ : Set F)))
    (x : OperatorSpace o ∅ A c d) :
    Φ (rep o ∅ A c d (QuotientGroup.mk f) hd x) = T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap := by
  have e : Φ ∘ₗ (rep o ∅ A c d (QuotientGroup.mk f) hd).toLinearMap =
      (LinearMap.llcomp ℂ _ _ _ T.toLinearMap) ∘ₗ
        (LinearMap.lcomp ℂ _ T.symm.toLinearMap) ∘ₗ Φ := by
    refine LinearMap.ext_on_range (span_range_operatorSpace_mk o ∅ A c d) fun K => ?_
    obtain ⟨K', hK'⟩ := exists_shadow_eq_image f.2 K
    obtain ⟨L, hL⟩ := exists_coe_eq_shadow (o := o) K
    obtain ⟨L', hL'⟩ := exists_coe_eq_shadow (o := o) K'
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
    rw [rep_mk_of_shadow hd f rfl hK', hΦ K L hL, hΦ K' L' hL']
    show _ = T.toLinearMap ∘ₗ WRT.skeinOperator s ℂ A _ ∘ₗ T.symm.toLinearMap
    rw [← LinearMap.comp_assoc, hT L L' (by rw [hL', hK', hL]), LinearMap.comp_assoc,
      LinearEquiv.comp_coe, LinearEquiv.symm_trans_self]
    rfl
  exact LinearMap.congr_fun e x

omit [T2Space F] in
/-- **A diffeomorphism that extends over the first handlebody.**  If `φ` is `f × id` on the collar,
the automorphism which sends the vector of every framed link `L` of the handlebody to that of
`φ(L)` carries the operator of every framed link of `F × ℝ` to that of its image under `f × id`. -/
theorem comp_skeinOperator_of_extension {f : Surface.diffeoGroup o (∅ : Set F)}
    {φ : s.lower → s.lower} (hφ : ContMDiff (𝓡 3) (𝓡 3) ∞ φ) (hφi : Injective φ)
    (hφo : s.lowerOrientation.Preserves s.lowerOrientation φ)
    (hcol : ∀ q : F × ℝ, φ (s.collar q) = s.collar ((f : F ≃ₜ F) q.1, q.2))
    {T : WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A}
    (hT : ∀ L₁, T (WRT.BHMVSpace.ofLink s ℂ A L₁) = WRT.BHMVSpace.ofLink s ℂ A (L₁.map φ))
    (L L' : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ))
    (hLL' : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ))) :
    T.toLinearMap ∘ₗ WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L) =
      WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L') ∘ₗ
        T.toLinearMap := by
  have := s.compactSpace
  suffices e : T.toLinearMap ∘ₗ
        WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L) ∘ₗ
          WRT.BHMVSpace.mk s ℂ A =
      WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L') ∘ₗ
        T.toLinearMap ∘ₗ WRT.BHMVSpace.mk s ℂ A by
    refine LinearMap.ext fun q => ?_
    obtain ⟨u, rfl⟩ : ∃ u, WRT.BHMVSpace.mk s ℂ A u = q := Submodule.mkQ_surjective _ q
    exact LinearMap.congr_fun e u
  refine SkeinModule.hom_ext _ ℂ A fun L₁ => ?_
  obtain ⟨L₂, hiso, hoff⟩ :=
    s.isSplittingCollar.exists_isotopic_disjoint_collar s.preserves_lower s.coe_collar L₁
  obtain ⟨K, hK⟩ := s.isSplittingCollar.exists_coe_eq_collar_union s.preserves_lower s.coe_collar
    L hoff
  have hact := s.isCollarAction_collarAction ℂ A
  have hK' : ((K.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) =
      s.collar '' (L' : Set (F × ℝ)) ∪ ((L₂.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) := by
    rw [FramedLink.coe_map hφ hφi hφo, FramedLink.coe_map hφ hφi hφo, hK, image_union, hLL',
      image_image, image_image]
    simp only [hcol, Prod.map, id_eq]
  have hoff' : Disjoint (range s.collar) ((L₂.map φ : FramedLink (𝓡 3) s.lower) : Set s.lower) := by
    rw [FramedLink.coe_map hφ hφi hφo, Set.disjoint_right]
    rintro _ ⟨y, hy, rfl⟩ ⟨q, hq⟩
    refine Set.disjoint_right.1 hoff hy ⟨((f : F ≃ₜ F).symm q.1, q.2), hφi ?_⟩
    rw [hcol, Homeomorph.apply_symm_apply, hq]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
    SkeinModule.mk_eq_of_isotopic _ ℂ A hiso, WRT.HeegaardSplitting.skeinOperator_mk,
    hact L L₂ K hoff hK]
  change T (WRT.BHMVSpace.ofLink s ℂ A K) =
    WRT.skeinOperator s ℂ A _ (T (WRT.BHMVSpace.ofLink s ℂ A L₂))
  rw [hT, hT]
  change _ = WRT.skeinOperator s ℂ A _ (WRT.BHMVSpace.mk s ℂ A _)
  rw [WRT.HeegaardSplitting.skeinOperator_mk, hact L' (L₂.map φ) (K.map φ) hoff' hK']
  rfl

/-- **The bijective case.**  Suppose that the operators of framed links span the endomorphisms of
the space `V` of the splitting, and that only the skeins of the radical act by zero.  Then the
operator space is identified with the endomorphisms of `V`, the class of a framed link going to its
operator, and there is a homomorphism `ρ` to the automorphisms of `V` modulo scalars such that an
automorphism represents `ρ φ` exactly when the quantum representation of `φ` is the conjugation by
it.  At every index of the theory `ρ` is its representation on `V`. -/
theorem exists_linearEquiv_end [Nonempty F] [IsEmpty (I.boundary F)]
    (hinj : ∀ x : SkeinAlgebra o ℂ A, WRT.skeinOperator s ℂ A x = 0 →
      x ∈ radical (thickenedOrientation o) A)
    (hspan : Submodule.span ℂ (range fun L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ) =>
      WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L)) = ⊤) :
    ∃ (Φ : OperatorSpace o ∅ A c d ≃ₗ[ℂ] Module.End ℂ (WRT.BHMVSpace s ℂ A))
      (ρ : Surface.Mod o (∅ : Set F) →* (WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A) ⧸
        Subgroup.center (WRT.BHMVSpace s ℂ A ≃ₗ[ℂ] WRT.BHMVSpace s ℂ A)),
      (∀ K (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)), (L : Set (F × ℝ)) = shadow K →
        Φ (OperatorSpace.mk o ∅ A c d K) =
          WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L)) ∧
      (∀ φ T, QuotientGroup.mk T = ρ φ ↔
        ∀ x, Φ (rep o ∅ A c d φ (preservesColours_empty d φ) x) =
          T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap) ∧
      ∀ p, 3 ≤ p → IsPrimitiveRoot A (2 * p) → WRT.IsQuantumRepresentation s p A ρ := by
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  have hΨi : Injective Ψ := by
    refine (injective_iff_map_eq_zero Ψ).2 fun k hk => ?_
    obtain ⟨y, rfl⟩ := radicalQuotientMk_surjective _ A k
    rw [hΨ] at hk
    refine radicalQuotientMk_eq_zero_iff.2 ?_
    have h := mapAlgHom_mem_radical (puncturedEmptyDiffeomorph I F).symm.contMDiff
      (puncturedEmptyDiffeomorph I F).symm.injective
      (Manifold.Orientation.Preserves.diffeomorph_symm (f := puncturedEmptyDiffeomorph I F)
        (o.restrictOpens_preserves (punctured (∅ : Set F)))) (hinj _ hk)
    have e : SkeinAlgebra.mapAlgHom (puncturedEmptyDiffeomorph I F).symm.contMDiff
        (puncturedEmptyDiffeomorph I F).symm.injective
        (Manifold.Orientation.Preserves.diffeomorph_symm (f := puncturedEmptyDiffeomorph I F)
          (o.restrictOpens_preserves (punctured (∅ : Set F))))
        (WRT.HeegaardSplitting.puncturedAlgHom A y) = y :=
      (closedSkeinAlgEquiv o A).symm_apply_apply y
    rwa [e] at h
  have hΨs : Surjective Ψ := by
    have h : ⊤ ≤ LinearMap.range Ψ.toLinearMap := by
      rw [← hspan, Submodule.span_le]
      rintro _ ⟨L, rfl⟩
      obtain ⟨K, -, hK⟩ := WRT.HeegaardSplitting.exists_lift (oF := o) (A := A) L
      exact ⟨radicalQuotientMk _ A (SkeinModule.mk _ ℂ A K), by
        rw [AlgHom.toLinearMap_apply, hΨ, hK]⟩
    exact LinearMap.range_eq_top.1 (top_le_iff.1 h)
  let Ψ' := AlgEquiv.ofBijective Ψ ⟨hΨi, hΨs⟩
  let Φ := (OperatorSpace.toRadicalQuotient o A c d).trans Ψ'.toLinearEquiv
  have hΦ : ∀ K (L : FramedLink (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)), (L : Set (F × ℝ)) = shadow K →
      Φ (OperatorSpace.mk o ∅ A c d K) =
        WRT.skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation o) ℂ A L) := fun K L hL =>
    (hΨ _).trans (congrArg (WRT.skeinOperator s ℂ A) (closedSkeinAlgEquiv_mk o A hL.symm))
  let R := fun φ : Surface.Mod o (∅ : Set F) => rep o ∅ A c d φ (preservesColours_empty d φ)
  have hR : ∀ φ, ∃ a : _ →ₐ[ℂ] _, ∀ y, Φ (R φ (Φ.symm y)) = Ψ' (a (Ψ'.symm y)) := fun φ => by
    obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    exact ⟨radicalQuotientAlgHom f.2 A, fun y => congrArg Ψ'
      ((OperatorSpace.toRadicalQuotient_rep o A c d f _).trans
        (congrArg _ (LinearEquiv.apply_symm_apply _ _)))⟩
  let α : Surface.Mod o (∅ : Set F) →* (Module.End ℂ (WRT.BHMVSpace s ℂ A) ≃ₐ[ℂ]
      Module.End ℂ (WRT.BHMVSpace s ℂ A)) :=
    { toFun φ := AlgEquiv.ofLinearEquiv (Φ.symm.trans ((R φ).trans Φ))
        (by
          obtain ⟨a, ha⟩ := hR φ
          exact (ha 1).trans (by simp))
        (fun x y => by
          obtain ⟨a, ha⟩ := hR φ
          exact (ha _).trans (by rw [map_mul, map_mul, map_mul, ← ha, ← ha]; rfl))
      map_one' := AlgEquiv.ext fun y => by
        show Φ (R 1 (Φ.symm y)) = y
        rw [show R 1 = 1 from rep_one _]
        exact Φ.apply_symm_apply y
      map_mul' φ ψ := AlgEquiv.ext fun y => by
        show Φ (R (φ * ψ) (Φ.symm y)) = Φ (R φ (Φ.symm (Φ (R ψ (Φ.symm y)))))
        rw [show R (φ * ψ) = R φ * R ψ from rep_mul _ _, Φ.symm_apply_apply]
        rfl }
  let ρ := (LinearEquiv.quotientCenterEquivAlgAut ℂ (WRT.BHMVSpace s ℂ A)).symm.toMonoidHom.comp α
  have hρ : ∀ φ T, QuotientGroup.mk T = ρ φ ↔
      ∀ x, Φ (R φ x) = T.toLinearMap ∘ₗ Φ x ∘ₗ T.symm.toLinearMap := fun φ T => by
    show _ = (LinearEquiv.quotientCenterEquivAlgAut ℂ (WRT.BHMVSpace s ℂ A)).symm (α φ) ↔ _
    rw [MulEquiv.eq_symm_apply, LinearEquiv.quotientCenterEquivAlgAut_mk]
    refine ⟨fun h x => ?_, fun h => AlgEquiv.ext fun y => ?_⟩
    · rw [← LinearEquiv.conjAlgAut_apply, h]
      show _ = Φ (R φ (Φ.symm (Φ x)))
      rw [Φ.symm_apply_apply]
    · show _ = Φ (R φ (Φ.symm y))
      rw [h, Φ.apply_symm_apply, LinearEquiv.conjAlgAut_apply]
  refine ⟨Φ, ρ, hΦ, hρ, fun p hp hA => ⟨hp, hA, fun ρ' => ⟨fun h => MonoidHom.ext fun φ => ?_, ?_⟩⟩⟩
  · obtain ⟨f, rfl⟩ := QuotientGroup.mk_surjective φ
    obtain ⟨T, hT⟩ := QuotientGroup.mk_surjective (ρ' (QuotientGroup.mk f))
    rw [← hT]
    exact (hρ _ T).2 (apply_rep_eq_conj s (Φ := Φ.toLinearMap) hΦ (h f T hT) _)
  · rintro rfl f T hT L L' hL
    obtain ⟨K, hK, -⟩ := WRT.HeegaardSplitting.exists_lift (oF := o) (A := A) L
    obtain ⟨K', hK', -⟩ := WRT.HeegaardSplitting.exists_lift (oF := o) (A := A) L'
    have h := (hρ _ T).1 hT (OperatorSpace.mk o ∅ A c d K)
    rw [show R (QuotientGroup.mk f) (OperatorSpace.mk o ∅ A c d K) =
        OperatorSpace.mk o ∅ A c d K' from
      rep_mk_of_shadow _ f rfl (by rw [hK', hK, hL]), hΦ K L hK.symm, hΦ K' L' hK'.symm] at h
    rw [h, LinearMap.comp_assoc, LinearMap.comp_assoc, LinearEquiv.comp_coe,
      LinearEquiv.self_trans_symm]
    rfl

/-- If the quotient of the skein algebra by its radical is a simple ring, only the skeins of the
radical act by zero on the space of the splitting. -/
theorem mem_radical_of_isSimpleRing [Nonempty F]
    [IsSimpleRing (radicalIdeal (o.restrictOpens (punctured (∅ : Set F))) A).ringCon.Quotient]
    {x : SkeinAlgebra o ℂ A} (hx : WRT.skeinOperator s ℂ A x = 0) :
    x ∈ radical (thickenedOrientation o) A := by
  obtain ⟨Ψ, hΨ⟩ := s.exists_algHom_radicalQuotient A
  have : Nontrivial (Module.End ℂ (WRT.BHMVSpace s ℂ A)) :=
    ⟨⟨1, 0, fun h => s.mk_mk_empty_ne_zero ℂ A (LinearMap.congr_fun h _)⟩⟩
  obtain ⟨y, rfl⟩ := (closedSkeinAlgEquiv o A).surjective x
  have hy : Ψ (radicalQuotientMk _ A y) = 0 := (hΨ y).trans hx
  rw [map_eq_zero_iff Ψ Ψ.toRingHom.injective] at hy
  exact mapAlgHom_mem_radical (puncturedEmptyDiffeomorph I F).contMDiff
    (puncturedEmptyDiffeomorph I F).injective (o.restrictOpens_preserves (punctured (∅ : Set F)))
    (radicalQuotientMk_eq_zero_iff.1 hy)

/-- **The torus at the first level.**  On the Clifford torus at a primitive twelfth root of unity
the operators of framed links span the endomorphisms of the space of the splitting, and only the
skeins of the radical act by zero. -/
theorem span_eq_top_and_mem_radical_torus
    (s : WRT.HeegaardSplitting Surface.torusOrientation 1) (hl : s.lower = WRT.Clifford.lower)
    (hb : s.bicollar = WRT.Clifford.bicollar) {A : ℂˣ} (hA : IsPrimitiveRoot A 12) :
    Submodule.span ℂ (range fun L : FramedLink (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        ((Circle × Circle) × ℝ) => WRT.skeinOperator s ℂ A
          (SkeinModule.mk (thickenedOrientation Surface.torusOrientation) ℂ A L)) = ⊤ ∧
      ∀ x : SkeinAlgebra Surface.torusOrientation ℂ A, WRT.skeinOperator s ℂ A x = 0 →
        x ∈ radical (thickenedOrientation Surface.torusOrientation) A := by
  have hA2 := (isPrimitiveRoot_twelve_iff_sq_add_sq A).1 hA
  have := nontrivial_radicalQuotient_torus A (pow_six_eq_neg_one_of_sq_add_sq A hA2)
  obtain ⟨Θ, -⟩ := (isInvolutiveFamily_puncturedSlopeClass A hA2).exists_algEquiv_matrix
    (by simp) hA2 (span_radicalQuotientMk_torus A hA2)
  have := IsSimpleRing.of_ringEquiv Θ.symm.toRingEquiv inferInstance
  exact ⟨WRT.Clifford.span_range_skeinOperator_eq_top s hl hb (r := 3) (by norm_num)
    (IsPrimitiveRoot.coe_units_iff.2 hA), fun _ => mem_radical_of_isSimpleRing s⟩

end FurtherNotions

end
