import Mathlib.AlgebraicGeometry.Sites.Representability

/-!
# Zariski sheaves with open charts are representable

An element `ξ ∈ F(A)` of a presheaf `F` on schemes is an open chart when `T`-valued points of `A`
are determined by the elements of `F(T)` that they induce, and the elements of `F(T)` that are
induced are those that live over an open subscheme. A Zariski sheaf that is covered by open charts
is representable (the form of `AlgebraicGeometry.Scheme.LocalRepresentability.isRepresentable` in
terms of elements).
-/

universe u

open CategoryTheory Opposite Limits AlgebraicGeometry Scheme

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {F : Scheme.{u}ᵒᵖ ⥤ Type u}

/-- The element `ξ ∈ F(A)` makes `A` an open chart of the presheaf `F`: a morphism `b : T ⟶ A` is
determined by `b^* ξ`, and for every `q ∈ F(T)` there is an open subset `U` of `T` such that
`g^* q` is of the form `b^* ξ` exactly when `g` maps into `U`. -/
structure IsOpenChart {A : Scheme.{u}} (ξ : F.obj (op A)) : Prop where
  injective ⦃T : Scheme.{u}⦄ (b b' : T ⟶ A) (h : F.map b.op ξ = F.map b'.op ξ) : b = b'
  exists_opens ⦃T : Scheme.{u}⦄ (q : F.obj (op T)) : ∃ U : T.Opens,
    ∀ ⦃T' : Scheme.{u}⦄ (g : T' ⟶ T),
      (∃ b : T' ⟶ A, F.map b.op ξ = F.map g.op q) ↔ ∀ t, g t ∈ U

/-- An open chart is a relatively representable open immersion. -/
theorem IsOpenChart.presheaf {A : Scheme.{u}} {ξ : F.obj (op A)} (h : IsOpenChart ξ) :
    IsOpenImmersion.presheaf (yonedaEquiv.symm ξ) := by
  refine MorphismProperty.relative.of_exists fun T q => ?_
  obtain ⟨q, rfl⟩ := yonedaEquiv.symm.surjective q
  obtain ⟨U, hU⟩ := h.exists_opens q
  obtain ⟨b, hb⟩ := (hU U.ι).2 fun t => t.2
  refine ⟨U, yoneda.map b, U.ι, IsPullback.of_forall_isPullback_app fun T' => ?_, inferInstance⟩
  have w (g : T'.unop ⟶ U) : F.map (g ≫ b).op ξ = F.map (g ≫ U.ι).op q := by
    rw [op_comp, op_comp, F.map_comp, F.map_comp]
    exact congrArg (F.map g.op) hb
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩
  · ext g
    exact w g
  · rintro g g' ⟨-, hg⟩
    exact (cancel_mono U.ι).1 hg
  · intro (x : T'.unop ⟶ A) (y : T'.unop ⟶ T) (hxy : F.map x.op ξ = F.map y.op q)
    have hy : Set.range y ⊆ Set.range U.ι := by
      rintro _ ⟨t, rfl⟩
      simpa using (hU y).1 ⟨x, hxy⟩ t
    have hg := IsOpenImmersion.lift_fac U.ι y hy
    refine ⟨IsOpenImmersion.lift U.ι y hy, h.injective _ _ ((w _).trans ?_), hg⟩
    rw [hg, hxy]

/-- An open chart of the functor that a scheme `X` represents is an open subscheme of `X`. -/
theorem IsOpenChart.isOpenImmersion {A X : Scheme.{u}} {ξ : F.obj (op A)} (h : IsOpenChart ξ)
    (hX : F.RepresentableBy X) : IsOpenImmersion (hX.homEquiv.symm ξ) := by
  obtain ⟨f, rfl⟩ := hX.homEquiv.surjective ξ
  rw [Equiv.symm_apply_apply]
  have hq {T : Scheme.{u}} (g : T ⟶ X) : F.map g.op (hX.homEquiv (𝟙 X)) = hX.homEquiv g :=
    (hX.homEquiv_eq g).symm
  obtain ⟨U, hU⟩ := h.exists_opens (hX.homEquiv (𝟙 X))
  have hf : Set.range f ⊆ Set.range U.ι := by
    rintro _ ⟨t, rfl⟩
    simpa using (hU f).1 ⟨𝟙 A, by simp [hq]⟩ t
  obtain ⟨b, hb⟩ := (hU U.ι).2 fun t => t.2
  have hb' : b ≫ f = U.ι := hX.homEquiv.injective (by rw [hX.homEquiv_comp, hb, hq])
  have e := IsOpenImmersion.lift_fac U.ι f hf
  have h₁ : b ≫ IsOpenImmersion.lift U.ι f hf = 𝟙 _ := by
    rw [← cancel_mono U.ι, Category.assoc, e, hb', Category.id_comp]
  have h₂ : IsOpenImmersion.lift U.ι f hf ≫ b = 𝟙 A := h.injective _ _ (by
    rw [← hX.homEquiv_comp, ← hX.homEquiv_comp, Category.assoc, hb', e, Category.id_comp])
  have : IsIso (IsOpenImmersion.lift U.ι f hf) := ⟨b, h₂, h₁⟩
  rw [← e]
  infer_instance

/-- A Zariski sheaf is representable when it is covered by open charts. -/
theorem isRepresentable_of_isOpenChart {ι : Type u} {A : ι → Scheme.{u}}
    {ξ : ∀ i, F.obj (op (A i))} (hF : Presheaf.IsSheaf zariskiTopology F)
    (hξ : ∀ i, IsOpenChart (ξ i))
    (cover : ∀ (T : Scheme.{u}) (q : F.obj (op T)) (t : T), ∃ (i : ι) (U : T.Opens) (_ : t ∈ U)
      (b : U.toScheme ⟶ A i), F.map b.op (ξ i) = F.map U.ι.op q) : F.IsRepresentable := by
  have : Presheaf.IsLocallySurjective zariskiTopology
      (Sigma.desc fun i => yonedaEquiv.symm (ξ i)) := by
    constructor
    intro T q
    choose i U hU b hb using cover T q
    let 𝒰 : OpenCover T := T.openCoverOfIsOpenCover U
      (.mk (TopologicalSpace.Opens.ext (Set.eq_univ_of_forall fun t =>
        TopologicalSpace.Opens.mem_iSup.2 ⟨t, hU t⟩)))
    refine zariskiTopology.superset_covering ?_ 𝒰.mem_grothendieckTopology
    refine (Sieve.generate_le_iff _ _).2 ?_
    rintro W _ ⟨t⟩
    refine ⟨(Sigma.ι (fun i => yoneda.obj (A i)) (i t)).app _ (b t), ?_⟩
    refine Eq.trans ?_ (hb t)
    have := Sigma.ι_desc (fun i => yonedaEquiv.symm (ξ i)) (i t)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app this _) (b t)
  exact LocalRepresentability.isRepresentable (F := ⟨F, hF⟩) (fun i => (hξ i).presheaf)

end ComparisonTheorems.GeometricCanonicalBasis
