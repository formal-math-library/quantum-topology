import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.ClosedConstants
import Canon.StatementNotions.WebsterWilliamson.Adic.ChartImage

/-!
# Constant sheaves on closed substacks and their direct images from charts

Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. The constant sheaf on a
closed substack has an inverse image under `x`. Its direct image on the spectrum of `B` is the
constant sheaf on the closed subscheme with the same points.

## Main definitions

* `WebsterWilliamson.Weil.chartImageIso`: a sheaf on the spectrum of `B` is the direct image, if it
  has the same sections.
* `FurtherNotions.WebsterWilliamson.HaveSameZeros x Z Z'`: the functions in `Z'` have the same zeros on
  the spectrum of `B` as those in `Z` on the spectrum of `B ⧸ I`.
* `FurtherNotions.WebsterWilliamson.constantImageIso`,
  `FurtherNotions.WebsterWilliamson.adicConstantImageIso`: the direct image of a constant sheaf.
-/

open CategoryTheory Opposite WebsterWilliamson QuotientStack LisseEtale

noncomputable section

variable {k : Type} [Field k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F] {B : Type}
  [CommRing B] [Algebra k B] {I : Ideal B} {x : S.Points (B ⧸ I)}

section Sections

variable [Fintype k] [Algebra.IsAlgebraic k F] {hx : IsSmooth x} {R : Type} [CommRing R]

namespace WebsterWilliamson.Weil

theorem comp_chartImageConj_comp (σ : F ≃ₐ[k] F) {V W : ModuleCat.{0} R}
    (K : Sheaf (lisseEtaleTopology S F) (ModuleCat.{0} R)) (q : LisseEtale (affineStack k B) F)
    (f : V ⟶ K.obj.obj (op ((conj σ).obj ((chartFibre F hx).obj q))))
    (g : K.obj.obj (op ((conj σ).obj ((chartFibre F hx).obj q))) ⟶ W) :
    f ≫ ((chartImageConj F hx R σ).hom.app K).hom.app (op q) ≫ g = f ≫ g :=
  congrArg (f ≫ ·) (Category.id_comp _)

variable {K : Charts.WeilSheaf S F R} {L : Charts.WeilSheaf (affineStack k B) F R}
  {e : ∀ (q : LisseEtale (affineStack k B) F) (m : ℕ), L.obj.obj (op (q.toChart m)) ≅
    K.obj.obj (op (((chartFibre F hx).obj q).toChart m))}
  (he : ∀ {p q : LisseEtale (affineStack k B) F} (f : p ⟶ q) {m n : ℕ} (h : m ≤ n),
    L.obj.map (chartMap f h).op ≫ (e p m).hom =
      (e q n).hom ≫ K.obj.map (chartMap ((chartFibre F hx).map f) h).op)
  (he' : ∀ (q : LisseEtale (affineStack k B) F) (m : ℕ), L.obj.map (q.chartConj m).op ≫
    (e q m).hom = (e ((conj (Chart.frobenius k F).symm).obj q) m).hom ≫
      K.obj.map (((chartFibre F hx).obj q).chartConj m).op)

/-- The isomorphism of `chartImageIso` on the charts of one level. -/
def levelImageIso (m : ℕ) : levelSheaf L m ≅ (sheafChartImage F hx R).obj (levelSheaf K m) :=
  (fullyFaithfulSheafToPresheaf _ _).preimageIso (show (charts _ F m).op ⋙ L.obj ≅
    (chartFibre F hx).op ⋙ (charts S F m).op ⋙ K.obj from
      NatIso.ofComponents (fun q ↦ e q.unop m) fun f ↦ by
        dsimp
        exact he f.unop le_rfl)

theorem levelImageIso_map (q : LisseEtale (affineStack k B) F) {m n : ℕ} (h : m ≤ n) :
    L.obj.map (chartMap (𝟙 q) h).op ≫ (levelImageIso he m).hom.hom.app (op q) =
      (levelImageIso he n).hom.hom.app (op q) ≫
        K.obj.map (chartMap (𝟙 ((chartFibre F hx).obj q)) h).op :=
  (he (𝟙 q) h).trans (by rw [CategoryTheory.Functor.map_id]; rfl)

include he' in
theorem levelImageIso_conj (q : LisseEtale (affineStack k B) F) (m : ℕ) :
    (levelImageIso he m).hom.hom.app (op ((conj (Chart.frobenius k F).symm).obj q)) ≫
        ((chartImageConj F hx R (Chart.frobenius k F).symm).hom.app (levelSheaf K m)).hom.app
          (op q) ≫ ((levelFrobenius K).app (op m)).hom.app (op ((chartFibre F hx).obj q)) =
      ((levelFrobenius L).app (op m)).hom.app (op q) ≫ (levelImageIso he m).hom.hom.app (op q) := by
  let f : L.obj.obj (op (((conj (Chart.frobenius k F).symm).obj q).toChart m)) ⟶
    K.obj.obj (op (((conj (Chart.frobenius k F).symm).obj ((chartFibre F hx).obj q)).toChart m)) :=
    (e ((conj (Chart.frobenius k F).symm).obj q) m).hom
  refine Eq.trans ?_ (he' q m).symm
  exact comp_chartImageConj_comp _ (levelSheaf K m) q f
    (K.obj.map (((chartFibre F hx).obj q).chartConj m).op)

/-- Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. A sheaf on the charts
of the spectrum of `B` is the direct image of the inverse image under `x`, if its sections are those
on the parts over the spectrum of `B ⧸ I`. -/
def chartImageIso : (toSystem (affineStack k B) F R).obj L ≅
    (chartImage F hx R).obj ((toSystem S F R).obj K) :=
  ObjectProperty.isoMk _ (Endofunctor.Algebra.isoMk
    (NatIso.ofComponents (fun m ↦ levelImageIso he m.unop) fun i ↦ ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun q ↦ levelImageIso_map he q.unop i.unop.le)))
    (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun q ↦
      levelImageIso_conj he he' q.unop m.unop)))))

end WebsterWilliamson.Weil

end Sections

namespace FurtherNotions.WebsterWilliamson

/-- The functions in `Z'` have the same zeros on the spectrum of `B` as the functions in `Z` on the
spectrum of `B ⧸ I`. -/
def HaveSameZeros (x : S.Points (B ⧸ I)) (Z : Set (SemiInvariant S))
    (Z' : Set (SemiInvariant (affineStack k B))) : Prop :=
  ∀ P : PrimeSpectrum B, (∀ c ∈ Z', c.value (S := affineStack k B) (AlgHom.id k B) ∈ P.asIdeal) ↔
    ∃ Q : PrimeSpectrum (B ⧸ I), (∀ c ∈ Z, c.value x ∈ Q.asIdeal) ∧
      Q.comap (Ideal.Quotient.mk I) = P

/-- The functions in an ideal of `B`, as functions on the spectrum of `B`. -/
def functionsIn (J : Ideal B) : Set (SemiInvariant (affineStack k B)) :=
  {c | c.value (S := affineStack k B) (AlgHom.id k B) ∈ J}

variable (x) in
/-- The zeros on the spectrum of `B ⧸ I` of the functions in `Z` are those of an ideal of `B`. -/
theorem haveSameZeros_functionsIn (Z : Set (SemiInvariant S)) : HaveSameZeros x Z
    (functionsIn ((Ideal.span ((fun c ↦ c.value x) '' Z)).comap (Ideal.Quotient.mk I))) := by
  refine fun P ↦ ⟨fun hP ↦ ?_, ?_⟩
  · have h (b : B) (hb : Ideal.Quotient.mk I b ∈ Ideal.span ((fun c ↦ c.value x) '' Z)) :
        b ∈ P.asIdeal :=
      hP ⟨fun A _ _ (f : B →ₐ[k] A) ↦ f b, fun _ _ _ _ _ _ _ _ ↦ rfl, fun _ _ _ _ _ ↦ .refl _⟩ hb
    obtain ⟨Q, rfl⟩ := exists_comap_quotientMk_eq fun b hb ↦ h b (by
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hb]
      exact zero_mem _)
    refine ⟨Q, fun c hc ↦ ?_, rfl⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (c.value x)
    rw [← hb]
    exact h b (hb ▸ Ideal.subset_span ⟨c, hc, rfl⟩)
  · rintro ⟨Q, hQ, rfl⟩ c hc
    exact (Ideal.span_le (I := Q.asIdeal)).2 (Set.forall_mem_image.2 hQ) hc

variable (hx : IsSmooth x) {Z : Set (SemiInvariant S)} {Z' : Set (SemiInvariant (affineStack k B))}
  [Fintype k]

section Constant

variable [Algebra.IsAlgebraic k F] (q : LisseEtale (affineStack k B) F) (m : ℕ)

theorem mem_locus_iff_exists (h : HaveSameZeros x Z Z') (P : PrimeSpectrum q.ring) :
    P ∈ (q.toChart m).locus Z' ↔ ∃ Q : PrimeSpectrum (B ⧸ I), (∀ c ∈ Z, c.value x ∈ Q.asIdeal) ∧
      Q.comap (Ideal.Quotient.mk I) = P.comap q.ofAffine.toRingHom := by
  refine Iff.trans (forall₂_congr fun c _ ↦ ?_) (h (P.comap q.ofAffine.toRingHom))
  exact iff_of_eq (congrArg (· ∈ P.asIdeal) (c.map_value q.ofAffine (AlgHom.id k B :)).symm)

theorem comap_mem_locus_iff (h : HaveSameZeros x Z Z') (P : PrimeSpectrum (q.ring ⧸ q.ideal I)) :
    P.comap (Ideal.Quotient.mk (q.ideal I)) ∈ (q.toChart m).locus Z' ↔
      P ∈ (((chartFibre F hx).obj q).toChart m).locus Z := by
  have h' : P ∈ (((chartFibre F hx).obj q).toChart m).locus Z ↔
      ∀ c ∈ Z, c.value x ∈ (P.comap (q.overQuotient I).toRingHom).asIdeal :=
    forall₂_congr fun c _ ↦ (c.map_value (q.overQuotient I) x) ▸ Iff.rfl
  rw [mem_locus_iff_exists q m h, h']
  refine ⟨fun ⟨Q, hQ, e⟩ ↦ ?_, fun hP ↦ ⟨_, hP, rfl⟩⟩
  have : Q = P.comap (q.overQuotient I).toRingHom :=
    PrimeSpectrum.comap_injective_of_surjective _ Ideal.Quotient.mk_surjective e
  exact this ▸ hQ

theorem ideal_le_of_mem_locus (h : HaveSameZeros x Z Z') {P : PrimeSpectrum q.ring}
    (hP : P ∈ (q.toChart m).locus Z') : q.ideal I ≤ P.asIdeal := by
  obtain ⟨Q, -, e⟩ := (mem_locus_iff_exists q m h P).1 hP
  refine Ideal.map_le_iff_le_comap.2 fun b hb ↦ ?_
  change b ∈ (P.comap q.ofAffine.toRingHom).asIdeal
  rw [← e, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 hb]
  exact zero_mem _

/-- On a scheme over the spectrum of `B`, the zeros of the functions in `Z'` are the zeros of the
functions in `Z` on the part over the spectrum of `B ⧸ I`. -/
def locusHomeomorph (h : HaveSameZeros x Z Z') :
    (((chartFibre F hx).obj q).toChart m).locus Z ≃ₜ (q.toChart m).locus Z' :=
  let π : q.ring →+* q.ring ⧸ q.ideal I := Ideal.Quotient.mk (q.ideal I)
  let f (P : (((chartFibre F hx).obj q).toChart m).locus Z) : (q.toChart m).locus Z' :=
    ⟨PrimeSpectrum.comap π P.1, (comap_mem_locus_iff hx q m h P.1).2 P.2⟩
  have hπ : Function.Surjective π := Ideal.Quotient.mk_surjective
  have hf : Function.Bijective f := ⟨fun P Q e ↦ Subtype.ext
    (PrimeSpectrum.comap_injective_of_surjective π hπ (congrArg Subtype.val e)), fun P ↦ by
    obtain ⟨Q, hQ⟩ := exists_comap_quotientMk_eq (ideal_le_of_mem_locus q m h P.2)
    exact ⟨⟨Q, (comap_mem_locus_iff hx q m h Q).1 (hQ ▸ P.2)⟩, Subtype.ext hQ⟩⟩
  (Equiv.ofBijective f hf).toHomeomorphOfIsInducing
    (((PrimeSpectrum.comap_isInducing_of_surjective _ π hπ).comp .subtypeVal).codRestrict _)

variable {R : Type} [CommRing R] {M : ℕᵒᵖ ⥤ ModuleCat.{0} R} (θ : Aut M)

/-- The locally constant functions on the zeros. -/
def constantSectionsIso (h : HaveSameZeros x Z Z') :
    (locallyConstantSheaf F M θ Z').obj.obj (op (q.toChart m)) ≅
      (locallyConstantSheaf F M θ Z).obj.obj (op (((chartFibre F hx).obj q).toChart m)) :=
  (LocallyConstant.congrLeftₗ R (locusHomeomorph hx q m h).symm).toModuleIso

theorem constantSectionsIso_map (h : HaveSameZeros x Z Z') {p q : LisseEtale (affineStack k B) F}
    {m n : ℕ} (f : p.toChart m ⟶ q.toChart n)
    (g : ((chartFibre F hx).obj p).toChart m ⟶ ((chartFibre F hx).obj q).toChart n)
    (hp : g.power = f.power)
    (hf : g.algHom.comp (Ideal.Quotient.mkₐ k (q.ideal I)) =
      (Ideal.Quotient.mkₐ k (p.ideal I)).comp f.algHom) :
    (locallyConstantSheaf F M θ Z').obj.map f.op ≫ (constantSectionsIso hx p m θ h).hom =
      (constantSectionsIso hx q n θ h).hom ≫ (locallyConstantSheaf F M θ Z).obj.map g.op := by
  refine ModuleCat.hom_ext (LinearMap.ext fun s ↦ LocallyConstant.ext fun P ↦ ?_)
  let s' : LocallyConstant ((q.toChart n).locus Z') (M.obj (op n)) := s
  have h₁ : Chart.locusMap Z' f (locusHomeomorph hx p m h P) =
      locusHomeomorph hx q n h (Chart.locusMap Z g P) :=
    Subtype.ext (PrimeSpectrum.ext (Ideal.ext fun a ↦
      iff_of_eq (congrArg (· ∈ P.1.asIdeal) congr($hf a)).symm))
  have h₂ : (θ ^ f.power).hom.app (op m) = (θ ^ g.power).hom.app (op m) := by rw [hp]
  exact (congrArg (fun P ↦ valueMap M θ f (s' P)) h₁).trans congr($h₂ (M.map _ (s' _)))

/-- Let `x` be a smooth map to a quotient stack from the spectrum of `B ⧸ I`. The constant sheaf on
a closed substack has an inverse image under `x`. Its direct image on the spectrum of `B` is the
constant sheaf on a closed subscheme. -/
def constantImageIso (h : HaveSameZeros x Z Z') :
    (toSystem (affineStack k B) F R).obj (locallyConstantSheaf F M θ Z') ≅
      (Weil.chartImage F hx R).obj ((toSystem S F R).obj (locallyConstantSheaf F M θ Z)) :=
  Weil.chartImageIso (e := fun q m ↦ constantSectionsIso hx q m θ h)
    (fun f _ _ hm ↦ constantSectionsIso_map hx θ h (chartMap f hm)
      (chartMap ((chartFibre F hx).map f) hm) rfl rfl)
    fun q m ↦ constantSectionsIso_map hx θ h (q.chartConj m)
      (((chartFibre F hx).obj q).chartConj m) rfl rfl

end Constant

variable [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} (u : (IntegerRing E)ˣ)

/-- The direct image of a constant `ℓ`-adic sheaf on a closed substack. -/
def adicConstantImageIso (h : HaveSameZeros x Z Z') :
    closedConstant F u Z' ≅ (Adic.chartImage F E hx).obj (closedConstant F u Z) :=
  ObjectProperty.isoMk _ (constantImageIso hx (scalarAut _ u) h)

end FurtherNotions.WebsterWilliamson
