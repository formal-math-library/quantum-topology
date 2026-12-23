import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Points
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FreeValues
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Coordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Jacobian

/-!
# Generic coordinates on an open part of affine space

Let a space be an open part of affine space over a perfect field, where a polynomial is invertible.
Near a general point, a closed subspace is given by functions with free values. Their number is at
least the codimension of the point.

## Main definition

* `WebsterWilliamson.coordinateFunction hx a`: an element of the coordinate ring, as a function.

## Main results

* `WebsterWilliamson.exists_algHom_lift`: lifts with given values.
* `WebsterWilliamson.exists_haveFreeValues`: the generic coordinates.
-/

open MvPolynomial Matrix

noncomputable section

namespace WebsterWilliamson

variable {k σ : Type} [Field k] {D : MvPolynomial σ k}

/-- Polynomials with an invertible minor of the matrix of their partial derivatives take arbitrary
values at the lifts of a point along an ideal of square zero. -/
theorem exists_algHom_lift {B : Type} [CommRing B] [Algebra k B] {I : Ideal B} (hI : I ^ 2 = ⊥)
    {r : ℕ} {c : Fin r → MvPolynomial σ k} {e : Fin r → σ}
    {g : Localization.Away D →ₐ[k] B ⧸ I} (hg : IsUnit (g (algebraMap _ _
      (Matrix.of fun i j ↦ pderiv (e j) (c i)).det))) {v : Fin r → B}
    (hv : ∀ i, Ideal.Quotient.mk I (v i) = g (algebraMap _ _ (c i))) :
    ∃ g' : Localization.Away D →ₐ[k] B, (Ideal.Quotient.mkₐ k I).comp g' = g ∧
      ∀ i, g' (algebraMap _ _ (c i)) = v i := by
  classical
  have hI' : IsNilpotent I := ⟨2, hI⟩
  let ψ := g.comp (IsScalarTower.toAlgHom k (MvPolynomial σ k) (Localization.Away D))
  have key {w : σ → B} (hw : ∀ s, Ideal.Quotient.mk I (w s) = ψ (X s)) (p : MvPolynomial σ k) :
      Ideal.Quotient.mk I (aeval w p) = ψ p :=
    congr($(algHom_ext (f := (Ideal.Quotient.mkₐ k I).comp (aeval w)) (g := ψ)
      fun s ↦ by simpa using hw s) p)
  choose u hu using fun s ↦ Ideal.Quotient.mk_surjective (ψ (X s))
  let M : Matrix (Fin r) (Fin r) B := .of fun i j ↦ aeval u (pderiv (e j) (c i))
  have hM : IsUnit M.det := by
    have h : M.det = aeval u (Matrix.of fun i j ↦ pderiv (e j) (c i)).det := by
      rw [AlgHom.map_det]
      rfl
    rw [← hI'.isUnit_quotient_mk_iff, h, key hu]
    exact hg
  let d : Fin r → B := M⁻¹ *ᵥ fun i ↦ v i - aeval u (c i)
  have hd (j) : d j ∈ I := by
    change (M⁻¹ *ᵥ _) j ∈ I
    rw [mulVec, dotProduct]
    refine sum_mem fun i _ ↦ I.mul_mem_left _ ?_
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hv, key hu]
    exact sub_self _
  let w := u + ∑ j, Pi.single (e j) (d j)
  have hw (s) : Ideal.Quotient.mk I (w s) = ψ (X s) := by
    change Ideal.Quotient.mk I (u s + (∑ j, Pi.single (e j) (d j) : σ → B) s) = _
    rw [map_add, hu, Finset.sum_apply, map_sum, Finset.sum_eq_zero, add_zero]
    intro j _
    rw [Ideal.Quotient.eq_zero_iff_mem, Pi.single_apply]
    split_ifs
    exacts [hd j, I.zero_mem]
  have hD : IsUnit (aeval w D) := by
    rw [← hI'.isUnit_quotient_mk_iff, key hw]
    exact (IsLocalization.Away.algebraMap_isUnit D).map g
  let g' : Localization.Away D →ₐ[k] B :=
    IsLocalization.liftAlgHom (M := Submonoid.powers D) (f := aeval w) (by
      rintro ⟨_, n, rfl⟩
      simpa using hD.pow n)
  have hg' (p) : g' (algebraMap _ _ p) = aeval w p := IsLocalization.lift_eq _ _
  refine ⟨g', Localization.algHom_ext _ (AlgHom.ext fun p ↦ ?_), fun i ↦ ?_⟩
  · exact (congrArg (Ideal.Quotient.mk I) (hg' p)).trans (key hw p)
  · have h : M *ᵥ d = fun i ↦ v i - aeval u (c i) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    rw [hg', aeval_add_sum_single hI u e hd]
    exact (congrArg (aeval u (c i) + ·) (congrFun h i)).trans (add_sub_cancel _ _)

section

open QuotientStack

variable {A : Type} [CommRing A] [Algebra k A] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)] {x : T.Points A}
  (hx : ∀ (B : Type) [CommRing B] [Algebra k B] (y : T.Points B),
    ∃! f : A →ₐ[k] B, mapPoint f x = y)

/-- The element `a` of the coordinate ring of a space, as a function on the space. -/
def coordinateFunction (a : A) : SemiInvariant T :=
  .ofSubsingleton (fun B _ _ y ↦ (hx B y).choose a) fun B C _ _ _ _ g y ↦
    congr($((hx C (mapPoint g y)).unique (y₁ := g.comp (hx B y).choose)
      ((mapPoint_comp _ _ _).trans (congrArg _ (hx B y).choose_spec.1))
        (hx C (mapPoint g y)).choose_spec.1) a)

theorem value_coordinateFunction {B : Type} [CommRing B] [Algebra k B] (f : A →ₐ[k] B) (a : A) :
    (coordinateFunction hx a).value (mapPoint f x) = f a :=
  congr($((hx B (mapPoint f x)).unique (hx B (mapPoint f x)).choose_spec.1 rfl) a)

end

open QuotientStack FurtherNotions.WebsterWilliamson

variable [Finite σ] [PerfectField k] {T : QuotientStack k}
  [∀ (A : Type) [CommRing A] [Algebra k A], Subsingleton (T.Group A)]
  {x : T.Points (Localization.Away D)} (hx : ∀ (B : Type) [CommRing B] [Algebra k B]
    (y : T.Points B), ∃! f : Localization.Away D →ₐ[k] B, mapPoint f x = y)

include hx

/-- **Generic coordinates.** Let `V` be an open subspace that is not contained in `U`. There is a
point `f` of `V` outside `U` with an open neighbourhood `W` such that on `W` functions with free
values vanish outside `U`. Their number is at least the codimension of `f`. -/
theorem exists_haveFreeValues {U V : OpenPart T} (h : ¬ V.1 ≤ U.1) :
    ∃ (W : OpenPart T) (r : ℕ) (c : Fin r → SemiInvariant T), ¬ W.1 ≤ U.1 ∧
      HaveFreeValues W ∅ c ∧ (∀ (L : Type) [Field L] [Algebra k L] (y : T.Points L), y ∈ W.1 L →
        y ∉ U.1 L → ∀ i, (c i).value y = 0) ∧ ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
          (f : Localization.Away D →ₐ[k] L), mapPoint f x ∈ V.1 L ∧ mapPoint f x ∉ U.1 L ∧
            Nat.card σ ≤ r + Algebra.trdeg k f.range := by
  classical
  let A := Localization.Away D
  obtain ⟨I, hI⟩ := U.2 A x
  obtain ⟨I', hI'⟩ := V.2 A x
  have hU {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L) :
      mapPoint f x ∉ U.1 L ↔ I ≤ RingHom.ker f.toRingHom := by
    rw [hI, ← not_iff_not, not_not]
    exact map_eq_top_iff_not_le_ker f.toRingHom I
  have hV {L : Type} [Field L] [Algebra k L] (f : A →ₐ[k] L) :
      mapPoint f x ∈ V.1 L ↔ ¬ I' ≤ RingHom.ker f.toRingHom :=
    (hI' L f).trans (map_eq_top_iff_not_le_ker f.toRingHom I')
  -- a general point
  obtain ⟨L, _, _, f, hfI, hfV⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (f : A →ₐ[k] L),
      RingHom.ker f.toRingHom ∈ I.minimalPrimes ∧ mapPoint f x ∈ V.1 L := by
    obtain ⟨L, _, _, g, hgV, hgU⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (g : A →ₐ[k] L),
        mapPoint g x ∈ V.1 L ∧ mapPoint g x ∉ U.1 L := by
      by_contra! h'
      refine h fun B _ _ y hy ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_
      obtain ⟨g, hg, -⟩ := hx L (mapPoint f y)
      exact hg ▸ h' L _ _ g (hg.symm ▸ OpenPart.map f hy)
    have := RingHom.ker_isPrime g.toRingHom
    obtain ⟨P, hP, hPg⟩ := Ideal.exists_minimalPrimes_le ((hU g).1 hgU)
    have := hP.isPrime
    obtain ⟨L', _, _, f, rfl⟩ := exists_ker_eq k P
    exact ⟨L', _, _, f, hP, (hV f).2 fun h ↦ (hV g).1 hgV (h.trans hPg)⟩
  let φ := algebraMap (MvPolynomial σ k) A
  let P := (RingHom.ker f.toRingHom).comap φ
  have hP : P ∈ (I.radical.comap φ).minimalPrimes := by
    rw [IsLocalization.minimalPrimes_comap (Submonoid.powers D)]
    exact ⟨_, I.radical_minimalPrimes.ge hfI, rfl⟩
  obtain ⟨r, c, e, b, -, -, hb, -, hdet, hc, hbJ⟩ := exists_isWeightedHomogeneous_jacobian
    (M := PUnit) (wt := 0) (J := ∅) (I.radical_isRadical.comap φ) (fun p hp m ↦ by
      have h : p.IsWeightedHomogeneous (0 : σ → PUnit) m := fun _ _ ↦ Subsingleton.elim _ _
      rwa [h.weightedHomogeneousComponent_same]) hP (by simp)
  have hP' := hP.isPrime
  refine ⟨(coordinateFunction hx (φ b)).openPart, r, fun i ↦ coordinateFunction hx (φ (c i)),
    fun h ↦ (hU f).2 hfI.le (h _ _ _ ?_), fun B _ _ I₀ hI₀ y hy _ v hv ↦ ?_,
      fun L' _ _ y _ hy i ↦ ?_, L, _, _, f, hfV, (hU f).2 hfI.le, ?_⟩
  · change IsUnit ((coordinateFunction hx (φ b)).value (mapPoint f x))
    rw [value_coordinateFunction]
    exact isUnit_iff_ne_zero.2 hb
  · obtain ⟨g, rfl, -⟩ := hx _ y
    have hy' : IsUnit (g (φ b)) := value_coordinateFunction hx g (φ b) ▸ hy
    obtain ⟨g', hg', hg''⟩ := exists_algHom_lift hI₀
      (isUnit_of_dvd_unit (map_dvd g (map_dvd φ hdet)) hy') fun i ↦
        (hv i).trans (value_coordinateFunction hx g _)
    exact ⟨mapPoint g' x, (mapPoint_comp _ _ _).symm.trans (congrArg (mapPoint · x) hg'), by simp,
      fun i ↦ (value_coordinateFunction hx g' _).trans (hg'' i)⟩
  · obtain ⟨g, rfl, -⟩ := hx _ y
    have := RingHom.ker_isPrime g.toRingHom
    exact (value_coordinateFunction hx g _).trans
      ((Ideal.IsPrime.radical_le_iff this).2 ((hU g).1 hy) (hc i))
  · have h₁ : P ∈ (Ideal.span (Set.range c)).minimalPrimes := by
      refine ⟨⟨hP', Ideal.span_le.2 ?_⟩, fun Q ⟨hQ, hQc⟩ hQP ↦ hP.2 ⟨hQ, fun p hp ↦ ?_⟩ hQP⟩
      · rintro _ ⟨i, rfl⟩
        exact hP.le (hc i)
      · refine (hQ.mem_or_mem (hQc ?_)).resolve_left fun h ↦ hb (hQP h)
        simpa using hbJ p hp
    have h₂ := Ideal.height_le_card_of_mem_minimalPrimes_span (Set.finite_range c) h₁
    have h₃ := Algebra.FiniteType.height_add_ringKrullDim_quotient k P
    obtain ⟨n, h₄, h₅⟩ := Algebra.FiniteType.exists_natCast_eq_trdeg_and_ringKrullDim k
      (A := MvPolynomial σ k ⧸ P)
    have h₆ : Nat.card σ ≤ r + n := by
      have h : (P.height : WithBot ℕ∞) ≤ r := by
        refine (WithBot.coe_le_coe.2 (h₂.trans ?_) : _ ≤ ((r : ℕ∞) : WithBot ℕ∞))
        rw [← Set.image_univ]
        exact_mod_cast (Set.ncard_image_le Set.finite_univ).trans_eq (by simp)
      rw [h₅, MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
        zero_add] at h₃
      exact_mod_cast h₃.symm.trans_le (add_le_add_left h _)
    let ψ : MvPolynomial σ k →ₐ[k] f.range := f.rangeRestrict.comp (IsScalarTower.toAlgHom k _ A)
    have hψ : RingHom.ker ψ = P := Ideal.ext fun p ↦ Subtype.ext_iff (a1 := ψ p) (a2 := 0)
    have h₇ := trdeg_le_of_injective (Ideal.Quotient.liftₐ P ψ hψ.ge)
      ((Ideal.injective_lift_iff hψ.ge).2 hψ)
    rw [h₄] at h₇
    exact (by exact_mod_cast h₆ : (Nat.card σ : Cardinal) ≤ r + n).trans (add_le_add_right h₇ _)

end WebsterWilliamson
