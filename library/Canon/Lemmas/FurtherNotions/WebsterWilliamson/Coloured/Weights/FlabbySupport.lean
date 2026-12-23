import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Weights.FlabbySheaves
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.OpenSupport
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SingleCover

/-!
# Flabby sheaves and sections with support

The part of a chart in an open substack is covered by finitely many étale subobjects. So a flabby
sheaf on a quotient stack has no higher cohomology with support in the complement of an open
substack, and the sections with support can be derived with flabby sheaves.

## Main definitions

* `FurtherNotions.WebsterWilliamson.IsCoveredBy U f`: the charts `q i` over a chart `p` cover its part
  in the open substack `U`.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_isCoveredBy`: there are finitely many étale subobjects.
* `FurtherNotions.WebsterWilliamson.IsFlabby.extAcyclic`,
  `FurtherNotions.WebsterWilliamson.isAcyclicClass_support`
-/

open CategoryTheory Opposite Abelian Limits WebsterWilliamson QuotientStack Chart Charts
open StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

universe w

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F]

/-- The inclusion of the part of a chart where a function is invertible is a monomorphism. -/
theorem mono_ofEtaleMap_away (p : Chart S F) (g : p.ring) :
    Mono (p.ofEtaleMap (Localization.Away g)) where
  right_cancellation {r} a b h := by
    have h' (f : r ⟶ p.ofEtale (Localization.Away g)) :
        (f ≫ p.ofEtaleMap (Localization.Away g)).translation = f.translation :=
      (congrArg (· * _) (map_one _)).trans (one_mul _)
    refine Hom.ext ?_ ((add_zero _).symm.trans (congr(($h).power).trans (add_zero _))) ?_
    · exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
        (S := Localization.Away g) (.powers g) (RingHom.ext fun a ↦ congr(($h).algHom a)))
    · rw [← h', ← h', h]

/-- The charts `q i` over a chart `p` cover the part of `p` in an open substack. -/
def IsCoveredBy (U : OpenPart S) {p : Chart S F} {ι : Type} {q : ι → Chart S F}
    (f : ∀ i, q i ⟶ p) : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra k B] (g : p.ring →ₐ[k] B), mapPoint g p.point ∈ U.1 B →
    ∀ P : PrimeSpectrum B,
      ∃ i, P.comap g.toRingHom ∈ Set.range (PrimeSpectrum.comap (f i).algHom.toRingHom)

/-- The part of a chart in an open substack is covered by finitely many étale subobjects. -/
theorem exists_isCoveredBy (U : OpenPart S) (p : Chart S F) :
    ∃ (n : ℕ) (q : Fin n → Chart S F) (f : ∀ i, q i ⟶ p), (∀ i, IsEtale (f i)) ∧
      (∀ i, Mono (f i)) ∧ (∀ i, openSubstack F U (q i)) ∧ IsCoveredBy U f := by
  obtain ⟨I, hI⟩ := U.2 p.ring p.point
  have : IsNoetherianRing p.ring := Algebra.FiniteType.isNoetherianRing F _
  obtain ⟨s, hs⟩ := (IsNoetherian.noetherian I : I.FG)
  let e := s.equivFin.symm
  refine ⟨s.card, _, fun i ↦ p.ofEtaleMap (Localization.Away (e i : p.ring)),
    fun i ↦ p.isEtale_ofEtaleMap _, fun i ↦ mono_ofEtaleMap_away p _, fun i ↦ ?_,
    fun B _ _ g hg P ↦ ?_⟩
  · refine (hI _ _).2 (Ideal.eq_top_of_isUnit_mem _ (Ideal.mem_map_of_mem _
      (hs.le (Ideal.subset_span (e i).2))) ?_)
    exact IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (e i : p.ring)) _
  · obtain ⟨i, hi⟩ : ∃ i, g (e i : p.ring) ∉ P.asIdeal := by
      by_contra! h
      refine P.isPrime.ne_top (top_le_iff.1 (((hI _ _).1 hg).ge.trans
        (Ideal.map_le_iff_le_comap.2 ?_)))
      rw [← hs, Ideal.span_le]
      exact fun c hc ↦ by simpa [e] using h (s.equivFin ⟨c, hc⟩)
    exact ⟨i, (PrimeSpectrum.localization_away_comap_range (Localization.Away (e i : p.ring))
      (e i : p.ring)).ge hi⟩

variable {R : Type} [CommRing R] {U : OpenPart S} {p : Chart S F}
  {N : Sheaf (etaleTopology S F) (ModuleCat.{0} R)}

/-- A section that vanishes on a cover of the part of a chart in an open substack vanishes there. -/
theorem IsCoveredBy.map_eq_zero {ι : Type} {q : ι → Chart S F} {f : ∀ i, q i ⟶ p}
    (hf : ∀ i, IsEtale (f i)) (hc : IsCoveredBy U f) {x : N.obj.obj (op p)}
    (hx : ∀ i, N.obj.map (f i).op x = 0) {t : Chart S F} (a : t ⟶ p) (ht : openSubstack F U t) :
    N.obj.map a.op x = 0 := by
  have h := hc t.ring a.algHom (a.translation_smul ▸ (U.1 _).smul_mem a.translation ht)
  choose i Q hQ using h
  choose r b c T hb e hT _ using fun P ↦ (hf (i P)).exists_pullback P (Q P) (hQ P).symm
  refine eq_of_map_eq N (f := b) (fun P ↦ ⟨r P, b P, ⟨_, 𝟙 _, _, ⟨P⟩, Category.id_comp _⟩, hb P,
    T P, hT P⟩) fun P ↦ ?_
  rw [map_zero, ← ConcreteCategory.comp_apply, ← N.obj.map_comp, ← op_comp, e, op_comp,
    N.obj.map_comp, ConcreteCategory.comp_apply, hx, map_zero]

/-- A section of the direct image from an open substack vanishes if it vanishes on the charts in
this substack. -/
theorem eq_zero_of_map_eq_zero {M : Sheaf (openTopology F U) (ModuleCat.{0} R)}
    {x : ((directImage F R U).obj M).obj.obj (op p)}
    (h : ∀ (t : Chart S F) (a : t ⟶ p), openSubstack F U t →
      ((directImage F R U).obj M).obj.map a.op x = 0) : x = 0 := by
  have hx : ModuleCat.ofHom (LinearMap.toSpanSingleton R _ x) = 0 := by
    refine directImage_hom_ext (Z := ModuleCat.of R R) fun t a ht ↦
      Eq.trans (ModuleCat.hom_ext (LinearMap.ext_ring ?_)) zero_comp.symm
    exact (congrArg (((directImage F R U).obj M).obj.map a.op) (one_smul R x)).trans (h t a ht)
  exact (one_smul R x).symm.trans (congr($hx 1))

variable (R U p) in
/-- The restriction of the free sheaf of a chart to the complement of an open substack is the
quotient by the free sheaves of the open subobjects in it. -/
theorem exists_isFreeQuotient_closedPart : ∃ (n : ℕ) (q : Fin n → Chart S F) (f : ∀ i, q i ⟶ p),
    (∀ i, IsEtale (f i)) ∧ (∀ i, Mono (f i)) ∧
      IsFreeQuotient f ((cokernel.π (extensionByZeroAdjunction F R U).counit).app
        (freeSheaf R p)) := by
  obtain ⟨n, q, f, hf, hf', hq, H⟩ := exists_isCoveredBy U p
  let adj := extensionByZeroAdjunction F R U
  have := (restrictionAdjunction F R U).leftAdjoint_preservesColimits
  refine ⟨n, q, f, hf, hf', epi_of_isColimit_cofork (isColimitCokernelApp adj.counit _),
    fun i ↦ sectionEquiv.injective ?_, fun {N} s h ↦ ?_⟩
  · exact (ModuleCat.subsingleton_of_isZero
      (isZero_sections (kernel_cokernel_counit adj (freeSheaf R p)) (hq i))).elim _ _
  · have h₁ : s ≫ (restrictionAdjunction F R U).unit.app N = 0 := by
      let η : N ⟶ (directImage F R U).obj ((restriction F R U).obj N) :=
        (restrictionAdjunction F R U).unit.app N
      refine sectionEquiv.injective (((sectionEquiv_comp s η).trans
        (eq_zero_of_map_eq_zero fun t a ht ↦ ?_)).trans (map_zero _).symm)
      rw [← NatTrans.naturality_apply, H.map_eq_zero hf (fun i ↦ ?_) a ht, map_zero]
      rw [← sectionEquiv_freeYonedaMap_comp, h, map_zero]
    have h₂ : adj.counit.app _ ≫ s = 0 := (counit_comp_eq_zero_iff adj).2
      ((comp_unit_eq_zero_iff (restrictionAdjunction F R U)).1 h₁)
    exact ⟨(isColimitCokernelApp adj.counit _).desc (CokernelCofork.ofπ s h₂),
      (isColimitCokernelApp adj.counit _).fac _ .one⟩

variable [HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} R))]

/-- A flabby sheaf has no higher cohomology with support in the complement of an open substack. -/
theorem IsFlabby.extAcyclic (hN : IsFlabby N) (U : OpenPart S) :
    extAcyclic (C := Sheaf (etaleTopology S F) (ModuleCat.{0} R)) (ObjectProperty.ofObj
      fun p : Chart S F ↦ (cokernel (extensionByZeroAdjunction F R U).counit).obj (freeSheaf R p))
        N := by
  rintro _ ⟨p⟩ n x
  obtain ⟨n, q, f, hf, hf', hπ⟩ := exists_isFreeQuotient_closedPart R U p
  exact hN.ext_isFreeQuotient_eq_zero hf hf' hπ x

variable (F R U) in
/-- The sections with support in the complement of an open substack can be derived with the sheaves
without higher cohomology with support there. -/
theorem isAcyclicClass_support : (kernel (restrictionAdjunction F R U).unit).IsAcyclicClass
    (FurtherNotions.WebsterWilliamson.extAcyclic (C := Sheaf (etaleTopology S F) (ModuleCat.{0} R))
      (ObjectProperty.ofObj fun p : Chart S F ↦
        (cokernel (extensionByZeroAdjunction F R U).counit).obj (freeSheaf R p))) := by
  refine isAcyclicClass_extAcyclic (C := Sheaf (etaleTopology S F) (ModuleCat.{0} R))
    fun X Y f hf ↦ ⟨fun {Z} u v h ↦ isSeparating_freeYoneda _ _ ?_⟩
  rintro _ ⟨p⟩ a
  let adj := closedAdjunction (extensionByZeroAdjunction F R U) (restrictionAdjunction F R U)
  obtain ⟨b, hb⟩ := hf _ ⟨p⟩ ((adj.homEquiv _ _).symm a)
  have ha : a = adj.homEquiv _ _ b ≫ (kernel (restrictionAdjunction F R U).unit).map f := by
    rw [← adj.homEquiv_naturality_right, hb, Equiv.apply_symm_apply]
  rw [ha, Category.assoc, h, Category.assoc]

end FurtherNotions.WebsterWilliamson
