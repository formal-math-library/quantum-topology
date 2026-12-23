import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.ClassBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.Coranks
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.FibreBases
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.KernelCocycles
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Strata.SchurCocycles
import Canon.Lemmas.StatementNotions.EtaleCohomology.Resolution.Existence

/-!
# The Schur basis of the pieces of the coloured comparison

A piece of the comparison of the second pages is the homology of a direct image from the stack of a
web in which the first columns of some square blocks are divided from the others. Products of Schur
classes of these columns give sections of it. At a point of a chart, those of the partitions in
boxes are a basis. The boxes belong to the coranks of the square blocks at the point.

## Main result

* `FurtherNotions.WebsterWilliamson.hasClassBasis_kernelWeb`

## Proof

Near a closed point, the square blocks have a normal form. So the projectors with images in their
kernels have there the cohomology of the projectors in the kernels at the point.
-/

universe w

open CategoryTheory Abelian WebsterWilliamson QuotientStack StatementNotions.EtaleCohomology
open _root_.StatementNotions.WebsterWilliamson Charts
open Matrix (fromBlocks)
open MvPolynomial (X)

noncomputable section

namespace WebsterWilliamson.Web

open BlockProjector Matrix

variable {N : ℕ} {W : Web N} {ι : Type} {m I r s : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  {k : Type} [CommRing k]

/-- Where the corank of a square block is less than the rank of the projectors in it, their images
do not lie in its kernel. -/
theorem ideal_kernelEquations_eq_top (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (he : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j))
    {A B : Type} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (f : A →ₐ[k] B)
    {x : (W.stack k).Points A} {e : ∀ t, Fin (m t) ≃ Fin (r t) ⊕ Fin (s t)}
    {U V : ∀ t, GL (Fin (m t)) A} {Y : ∀ t, Matrix (Fin (s t)) (Fin (s t)) A}
    (hM : ∀ t, matrixStack.points _ (((κ t).map k).onPoints x) =
      (U t).1 * (fromBlocks 1 0 0 (Y t)).submatrix (e t) (e t) * (V t).1) {t : ι} (ht : s t < I t)
    (ht' : I t ≤ m t) {y : (W.projectors (kernelColumns κ I) k).Points B}
    (hy : y.1 = mapPoint f x) : (kernelEquations κ I k).ideal y = ⊤ := by
  refine kernelIdeal_eq_top (e := e) (Y := fun t ↦ (Y t).map f) hκ (fun t i q ↦ ?_)
    (U := fun t ↦ GeneralLinearGroup.map f.toRingHom (U t))
    (V := fun t ↦ GeneralLinearGroup.map f.toRingHom (V t)) (fun t ↦ ?_) ht ht' y.2
  · exact ⟨(κ t).exists_col i q, fun ⟨j, hj⟩ ↦ hj ▸ he t i j⟩
  · rw [hy, Map.onPoints_mapPoint]
    refine (congrArg (fun M : Matrix (Fin (m t)) (Fin (m t)) A ↦ M.map f.toRingHom)
      (hM t)).trans ?_
    rw [Matrix.map_mul, Matrix.map_mul, map_submatrix_fromBlocks]
    rfl

end WebsterWilliamson.Web

namespace FurtherNotions.WebsterWilliamson

open BlockProjector Web

variable {N : ℕ} {W : Web N} [Finite W.Edge] {ι : Type} {m I : ι → ℕ} {κ : ∀ t, W.Corner (m t)}
  {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F] [Algebra.IsAlgebraic k F]
  [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]
  {J : UnitsResolution.{0, 0} k} {d : ℕ}
  (z : TwistClasses F ℓ (W.edges.projectors (kernelColumns (W := W) κ I) k) d)
  {l : ℕ} {b : ℤ} {n : ℕ}

omit [IsAlgClosed F] in
theorem power_counit_projectorAdjunction {D : W.Edge → Set (Fin N)} (q : Chart (W.stack k) F) :
    ((W.projectorAdjunction D k F).counit.app q).power = 0 := by
  rw [counit_projectorAdjunction]
  rfl

theorem hasCocycle_kernelCocycle {hD : ∀ x, kernelColumns κ I x = kernelColumns (W := W) κ I x}
    (hf : (W.toEdges.mapProjectors hD k).IsSmooth)
    {r : Chart (W.projectors (kernelColumns κ I) k) F} (h : r.level = l) :
    HasCocycle J ((z.pull @hf).toExt b n)
      (J.map n ((lift F r.point.2).restrictScalars k) (universalCocycle J z l b n)) :=
  hasCocycle_map_universalCocycle z (f := W.toEdges) (D' := kernelColumns κ I) hD @hf 1
    (fun _ ↦ one_smul _ _) h

variable {L : Sheaf (etaleTopology ((W.refined (kernelColumns κ I)).stack k) F)
    (ModuleCat.{0} ℤ_[ℓ])} {s : constantSheaf F ℓ ∅ b ⟶ L}
  {e : (inverseImage (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth
    ℤ_[ℓ]).obj (((kernelEquations κ I k).directImage F ℤ_[ℓ]).obj (constantSheaf F ℓ ∅ b)) ≅ L}
  {Λ : Type*} {d : Λ → ℕ}
  {z : ∀ i, TwistClasses F ℓ (W.edges.projectors (kernelColumns (W := W) κ I) k) (d i)}

/-- Classes on the projectors are a basis near a point, if their torsion cocycles on the projectors
with images in the kernels are a basis. -/
theorem isUnitBasis_kernelCocycle [Finite ι]
    (he : (inverseImage (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth
      ℤ_[ℓ]).map ((kernelEquations κ I k).restriction F _ _) ≫ e.hom = (constantIso F
        (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth ℓ b).hom ≫ s)
    {hD : ∀ x, kernelColumns κ I x = kernelColumns (W := W) κ I x}
    (hf : (W.toEdges.mapProjectors hD k).IsSmooth)
    {q : Chart (W.stack k) F} (hq : q.level = l) {Q : PrimeSpectrum q.ring} {T : Finset Λ}
    (hT : (∀ y, ℓ ^ l • y = 0 → J.d n _ y = 0 →
      ∃ (r : Chart (W.stack k) F) (g : r ⟶ q), Chart.IsEtale g ∧
        Q ∈ Set.range (PrimeSpectrum.comap g.algHom.toRingHom) ∧ ∃ a : Λ → ℤ,
          J.IsTorsionBoundary (ℓ ^ l) n
            (J.map n ((kernelEquations κ I k).closedAlgHom ((kernelPullback W I κ k F).map g)) y -
              ∑ i ∈ T, a i • kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj r))) ∧
      ∀ a : Λ → ℤ, J.IsTorsionBoundary (ℓ ^ l) n (∑ i ∈ T, a i •
        kernelCocycle J (z i) l b n ((kernelPullback W I κ k F).obj q)) →
          ∀ i ∈ T, ((ℓ ^ l : ℕ) : ℤ) ∣ a i) :
    IsUnitBasis (fun i ↦ directExt (W.isSmooth_fromRefined (kernelColumns κ I) k) s
      (((z i).pull @hf).pull @(W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth)
        n) T Q :=
  isUnitBasis_of_hasCocycle (ht := W.isLocalEquivalence_toProjectors (kernelColumns κ I) k)
    (e := e) rfl (fun i q hq ↦ hasCocycle_kernelCocycle (z i) @hf
      (r := (kernelPullback W I κ k F).obj q) hq) he power_counit_projectorAdjunction
        (fun _ ↦ rfl) hq hT.1 hT.2

/-- Near every closed point, classes on the projectors are a basis if their universal cocycles are a
basis wherever the strands of the square blocks are divided. -/
theorem exists_isUnitBasis [Finite ι] (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) (hI : ∀ t, I t ≤ m t)
    (he : (inverseImage (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth
      ℤ_[ℓ]).map ((kernelEquations κ I k).restriction F _ _) ≫ e.hom = (constantIso F
        (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth ℓ b).hom ≫ s)
    {hD : ∀ x, kernelColumns κ I x = kernelColumns (W := W) κ I x}
    (hf : (W.toEdges.mapProjectors hD k).IsSmooth) {T : (ι → ℕ) → Finset Λ}
    (hT : ∀ (s : ι → ℕ) (l : ℕ), (∀ t, I t ≤ s t) → (∀ t, s t ≤ m t) →
      ∀ {a : UniversalRing W.edge (kernelColumns κ I) F →ₐ[F]
        UniversalRing (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I)
          F}, (∀ y, ((universal W.edge (kernelColumns κ I) F y).map a.toRingHom).matrix =
            (universal (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I)
              F y).matrix) → J.IsTorsionBasis (ℓ ^ l) n
                (fun i ↦ J.map n (a.restrictScalars k) (universalCocycle J (z i) l b n)) (T s))
    (hT' : ∀ s t, s t < I t → T s = ∅) {p : Chart (W.stack k) F} (P : PrimeSpectrum p.ring)
    (hP : IsClosed {P}) :
    ∃ (q : Chart (W.stack k) F) (f : q ⟶ p) (Q : PrimeSpectrum q.ring), Chart.IsEtale f ∧
      Q.comap f.algHom.toRingHom = P ∧ IsUnitBasis (fun i ↦
        directExt (W.isSmooth_fromRefined (kernelColumns κ I) k) s (((z i).pull @hf).pull
          @(W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth) n)
            (T fun t ↦ corank ((κ t).map k) Q) Q := by
  obtain ⟨r, s', e', q, f, Q, n', θ, hf', rfl, hθ, hθQ, hM⟩ := (Corner.deformFreely (k := k) κ
    fun t t' h ↦ hκ (congrArg W.right h)).exists_localForm p P
  obtain ⟨Q', hQ', hQQ', h⟩ := exists_isClosed_specializes f Q hP
  refine ⟨q, f, Q', hf', h, isUnitBasis_kernelCocycle (J := J) he @hf rfl ?_⟩
  have hθQ' (i) : θ (X (.inr i)) ∈ Q'.asIdeal :=
    (PrimeSpectrum.le_iff_specializes Q Q').2 hQQ' (hθQ i)
  choose U V hUV using hM
  have h₁ : (fun t ↦ corank ((κ t).map k) Q') = s' := funext fun t ↦
    corank_eq_of_eq_mul_mul _ (hUV t) fun i j ↦ hθQ' ⟨t, i, j⟩
  rw [h₁]
  by_cases hIs : ∀ t, I t ≤ s' t
  · have h₂ (t) : s' t ≤ m t := by
      simpa using Fintype.card_le_of_injective _ ((e' t).symm.injective.comp Sum.inr_injective)
    obtain ⟨a, ha⟩ : ∃ a : UniversalRing W.edge (kernelColumns κ I) F →ₐ[F]
        UniversalRing (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s' y)) (kernelColumns κ I)
          F, ∀ y, ((universal W.edge (kernelColumns κ I) F y).map a.toRingHom).matrix =
            (universal (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s' y)) (kernelColumns κ I)
              F y).matrix :=
      ⟨lift F fun y ↦ (universal (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s' y))
        (kernelColumns κ I) F y).coarsen (fun _ _ h ↦ ((refinedBlocks_eq_iff _ _).1 h).1) rfl,
          fun y ↦ congrArg matrix (map_lift_universal _ y)⟩
    exact isTorsionBasis_kernelCocycle hκ hs rfl hQ' hIs hθ hθQ' (fun t ↦ ⟨U t, V t, hUV t⟩) ha
      (hT s' q.level hIs h₂ ha)
  · push Not at hIs
    obtain ⟨t, ht⟩ := hIs
    rw [hT' s' t ht]
    have h₂ := ideal_kernelEquations_eq_top hκ hs (projectorProjection (kernelColumns κ I) q).algHom
      hUV ht (hI t) (y := ((kernelPullback W I κ k F).obj q).point) rfl
    have h₃ : Subsingleton (((kernelPullback W I κ k F).obj q).ring ⧸
        (kernelEquations κ I k).ideal ((kernelPullback W I κ k F).obj q).point) :=
      Ideal.Quotient.subsingleton_iff.2 h₂
    have h₄ := J.subsingleton_obj n (((kernelPullback W I κ k F).obj q).ring ⧸
      (kernelEquations κ I k).ideal ((kernelPullback W I κ k F).obj q).point)
    refine ⟨fun y _ _ ↦ ⟨q, 𝟙 q, .id, ⟨Q', rfl⟩, 0, ?_⟩, fun _ _ i hi ↦
      absurd hi (Finset.notMem_empty i)⟩
    exact (congrArg (J.IsTorsionBoundary _ n) (Subsingleton.elim _ _)).mpr .zero

variable {s₀ s' i₀ : ℤ} {hn : s₀ + i₀ = 0} {h : s₀ + n = s'}

/-- Classes on the projectors are a basis of the homology of the direct image, if their universal
cocycles are a basis wherever the strands of the square blocks are divided. -/
theorem hasClassBasis_of_isTorsionBasis [Finite ι]
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) (hI : ∀ t, I t ≤ m t)
    (hs' : IsOpenQuotient (openSubstack_of_hom F (nonzeroPart (isBlockUnion_kernelEntries I hκ) k))
      s) {hD : ∀ x, kernelColumns κ I x = kernelColumns (W := W) κ I x}
    (hf : (W.toEdges.mapProjectors hD k).IsSmooth) {T : (ι → ℕ) → Finset Λ}
    (hT : ∀ (s : ι → ℕ) (l : ℕ), (∀ t, I t ≤ s t) → (∀ t, s t ≤ m t) →
      ∀ {a : UniversalRing W.edge (kernelColumns κ I) F →ₐ[F]
        UniversalRing (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I)
          F}, (∀ y, ((universal W.edge (kernelColumns κ I) F y).map a.toRingHom).matrix =
            (universal (fun y ↦ refinedBlocks (W.edge y) (kernelColumns κ s y)) (kernelColumns κ I)
              F y).matrix) → J.IsTorsionBasis (ℓ ^ l) n
                (fun i ↦ J.map n (a.restrictScalars k) (universalCocycle J (z i) l b n)) (T s))
    (hT' : ∀ s t, s t < I t → T s = ∅) :
    HasClassBasis hn (W.isSmooth_fromRefined (kernelColumns κ I) k) s (fun i ↦
      ((z i).pull @hf).pull @(W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth) h
        fun P ↦ T fun t ↦ corank ((κ t).map k) P := by
  obtain ⟨e, he⟩ := exists_map_restriction_comp_eq
    (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k)
      (fun _ _ _ ↦ mem_nonzeroPart_iff hκ) hs'
  refine isDirectBasis_of_isUnitBasis _ _ _ (fun f P ↦ ?_) (fun {p Z} hZ hZ' ↦ ?_)
    fun P hP ↦ exists_isUnitBasis hκ hs hI he @hf hT hT' P hP
  · exact congrArg T (funext fun t ↦ corank_comap ((κ t).map k) f P)
  · obtain ⟨U, hU, hZU, h⟩ := Matrix.exists_isOpen_rankAt_eq
      (fun t ↦ matrixStack.points _ (((κ t).map k).onPoints p.point)) hZ hZ'
    exact ⟨U, hU, hZU, fun P hP Q hQ ↦
      congrArg T (funext fun t ↦ congrArg (m t - ·) (h P hP Q hQ t))⟩

/-- The Schur classes of the partitions in boxes are a basis of the homology of the direct image of
a piece. -/
theorem hasClassBasis_kernelWeb [Fintype ι] (c : ChernClasses.{w} k F ℓ)
    (hκ : Function.Injective fun t ↦ W.right (κ t).vertex)
    (hs : ∀ t i j, W.edge (W.right (κ t).vertex) ((κ t).col i) =
      W.edge (W.right (κ t).vertex) ((κ t).col j)) (hI : ∀ t, I t ≤ m t)
    (he : ∀ t, (W.refined (kernelColumns κ I)).IsUnion (W.right (κ t).vertex)
      ((Fin.castLEEmb (hI t)).trans (κ t).col))
    (hs' : IsOpenQuotient (openSubstack_of_hom F (nonzeroPart (isBlockUnion_kernelEntries I hκ) k))
      s) : HasClassBasis hn (W.isSmooth_fromRefined (kernelColumns κ I) k) s
        (fun ν : ∀ t, Fin (I t) → ℕ ↦ schurClasses c he ν) h
          fun P ↦ boxes I (fun t ↦ corank ((κ t).map k) P) n := by
  obtain ⟨J⟩ := exists_unitsResolution k
  have hD (x) : kernelColumns κ I x = kernelColumns (W := W) κ I x := rfl
  have hf : (W.toEdges.mapProjectors hD k).IsSmooth := W.toEdges.isSmooth_mapProjectors _ k
  have hf' : ((W.toEdges.mapRefined hD).map k).IsSmooth :=
    (W.toEdges.mapRefined hD).isSmooth_map k (fun a ↦ isEmptyElim (α := W.edges.Vertex) a)
      fun a ↦ isEmptyElim (α := W.edges.Vertex) a
  have ht : (W.toProjectors (kernelColumns κ I) k).IsSmooth :=
    (W.isLocalEquivalence_toProjectors (kernelColumns κ I) k).isSmooth
  have he' (t) : (W.edges.refined (kernelColumns (W := W) κ I)).IsUnion (W.right (κ t).vertex)
      ((Fin.castLEEmb (hI t)).trans (κ t).col) := he t
  have key := hasClassBasis_of_isTorsionBasis (J := J) (hn := hn) (h := h)
    (z := fun ν : ∀ t, Fin (I t) → ℕ ↦ projectorClasses c he' ν)
    hκ hs hI hs' @hf (T := fun s ↦ boxes I s n) (fun s l h₁ h₂ a ha ↦ ?_) fun s t hst ↦ ?_
  · refine (congrArg (fun z ↦ HasClassBasis hn _ s z h _) (funext fun ν ↦ ?_)).mp key
    rw [pull_projectorClasses c he' ν @hf @hf' he]
    exact pull_toProjectors_projectorClasses c he ν @ht
  · have hx (t i) : (κ t).col i ∈ kernelColumns κ s (W.right (κ t).vertex) ↔ (i : ℕ) < s t :=
      col_mem_firstColumns_iff hκ
    have hc (t) (i : Fin (I t)) : (κ t).col (Fin.castLE (hI t) i) ∈
        kernelColumns κ s (W.right (κ t).vertex) := (hx t _).2 (i.isLt.trans_le (h₁ t))
    refine isTorsionBasis_projectorClasses J c he' hκ (fun y ↦ Set.ext fun q ↦ ?_)
      (fun t i j ↦ (refinedBlocks_eq_iff _ _).2 ⟨hs t _ _, iff_of_true (hc t i) (hc t j)⟩) h₁
        (fun t i ↦ ?_) ha l n b
    · constructor
      · rintro ⟨t, ht, j, hj, rfl⟩
        exact ⟨t, ht, ⟨j, hj⟩, rfl⟩
      · rintro ⟨t, ht, j, rfl⟩
        exact ⟨t, ht, Fin.castLE (hI t) j, j.isLt, rfl⟩
    · exact card_refinedBlocks hκ (fun t i q ↦ ⟨fun h ↦ (κ t).exists_col i q h,
        fun ⟨j, hj⟩ ↦ hj ▸ hs t i j⟩) h₂ (i.isLt.trans_le (h₁ t))
  · refine Finset.eq_empty_of_forall_notMem fun ν hν ↦ ?_
    have := (mem_boxes.1 hν).1 t ⟨s t, hst⟩
    omega

end FurtherNotions.WebsterWilliamson
