/-
Open parts of the scheme of matrices of framed representations.
-/
import Canon.Lemmas.FockGoncharov.ModuliStack.GeometricPoints
import Canon.Lemmas.FockGoncharov.ModuliStack.OpenOrbit

/-!
# Framed representations given by matrices in an open part

The framed representations of which a translate is given by matrices in an open part of the scheme
of matrices form an open part of the scheme of framed representations.

## Main statements

* `FockGoncharov.exists_rational_translate`: matrices with a translate in an open part have one by
  rational matrices.
* `FockGoncharov.isOpenSub_matricesLocus`: the framed representations form an open part.
* `FockGoncharov.exists_universal_map_mem_of_dense`: dense parts of the scheme of framed
  representations that are stable under `PGL_m` are dense in the scheme of matrices.
-/

open AlgebraicGeometry ComplementaryLemmas CategoryTheory Matrix MvPolynomial
open scoped MatrixGroups

noncomputable section

namespace FockGoncharov

variable {m g n : ℕ}

namespace FramedMatrices

/-- The matrices of a framed representation are determined by those of the loops and flags. -/
theorem family_injective [NeZero m] {R : Type*} [CommRing R] :
    Function.Injective (family : FramedMatrices m g n R → _) := by
  intro y y' e
  have ha : y.a = y'.a := funext fun i => congrFun e (.inl (.inl i))
  have hb : y.b = y'.b := funext fun i => congrFun e (.inl (.inr (.inl i)))
  have hh : y.h = y'.h := funext fun i => congrFun e (.inr i)
  have ht : ∀ k, y.h k * y.t k * (y.h k)⁻¹ = y'.h k * y'.t k * (y'.h k)⁻¹ := fun k =>
    congrFun e (.inl (.inr (.inr k)))
  refine FramedMatrices.ext ha hb hh (funext fun k => ?_) ?_
  · have := ht k
    rwa [hh, mul_left_inj, mul_right_inj] at this
  · have h1 := y.relation
    rw [ha, hb, funext ht, y'.relation] at h1
    have h2 := congrArg (fun u : GL (Fin m) R => u 0 0) h1
    exact Units.ext (by simpa using h2.symm)

end FramedMatrices

/-- **Rational translates.**  If a translate of the matrices `y` over `B` at a point of `B` lies in
the open part `h ≠ 0` of the scheme of matrices, then so does the value of a translate over `B`. -/
theorem exists_rational_translate [NeZero m] [NeZero n] {B : Type} [CommRing B] [Algebra ℚ B]
    (y : FramedMatrices m g n B) {K : Type} [CommRing K] [CharZero K] (hK : IsField K) (ψ : B →+* K)
    {f : FramedMatrices.Ring m g n →+* K} {b : MatrixAut m K}
    (hb : b • (y.map ψ).representation = ((FramedMatrices.universal m g n).map f).representation)
    {h : FramedMatrices.Ring m g n} (hf : f h ≠ 0) :
    ∃ (b' : MatrixAut m B) (f' : FramedMatrices.Ring m g n →ₐ[ℚ] B),
      b' • y.representation = ((FramedMatrices.universal m g n).map f'.toRingHom).representation ∧
        ψ (f' h) ≠ 0 := by
  let _ := hK.toField
  obtain ⟨a, rfl⟩ := MatrixAut.conj_surjective b
  -- the generic translate
  obtain ⟨aT, yT, -, hyT, haT⟩ := exists_isTranslate
    (TranslateRing.isUnit_discr_param (m := m) (L := Fin g ⊕ Fin g ⊕ Fin n) (f₀ := (0 : Fin n))
      (A := B)) fun q => GeneralLinearGroup.map (algebraMap B _) (y.family q)
  rw [← funext (FramedMatrices.family_map _ y)] at haT
  obtain ⟨z, rfl⟩ := FramedMatrices.exists_family_eq_of_isTranslate haT
  obtain ⟨fT, rfl⟩ := FramedMatrices.exists_map_universal_eq z
  have key : ∀ {R : Type} [CommRing R] (v : B →+* R) {θ : TranslateVar m _ (0 : Fin n) → R}
      (hθ : IsUnit (TranslateVar.discr θ)) (q),
      ((((FramedMatrices.universal m g n).map fT.toRingHom).map
        (TranslateRing.eval v hθ)).family q : Matrix (Fin m) (Fin m) R) =
          translate θ (fun q => ((y.map v).family q : Matrix (Fin m) (Fin m) R)) q := by
    intro R _ v θ hθ q
    rw [FramedMatrices.family_map]
    refine (congrArg (fun N : Matrix (Fin m) (Fin m) _ => N.map (TranslateRing.eval v hθ))
      (hyT q)).trans ?_
    rw [map_translate]
    simp only [TranslateRing.eval_param]
    congr 1
    funext q
    rw [FramedMatrices.family_map]
    ext i j
    exact TranslateRing.eval_algebraMap v hθ _
  obtain ⟨θ, c, -, hθ, hθy⟩ := (FramedMatrices.isTranslate_iff.2 hb).exists_translate_eq 0
  have hfT : (TranslateRing.eval ψ hθ).comp fT.toRingHom = f := FramedMatrices.hom_ext
    (FramedMatrices.family_injective (funext fun q => Units.ext ((key ψ hθ q).trans (hθy q))))
  -- rational parameters where `h` does not vanish
  obtain ⟨N, P, hP⟩ := IsLocalization.Away.surj
    (genericDiscr m (Fin g ⊕ Fin g ⊕ Fin n) (0 : Fin n) B) (fT h)
  have hval : ∀ {R : Type} [CommRing R] (v : B →+* R) {θ : TranslateVar m _ (0 : Fin n) → R}
      (hθ : IsUnit (TranslateVar.discr θ)),
      TranslateRing.eval v hθ (fT h) * TranslateVar.discr θ ^ N = eval₂Hom v θ P := by
    intro R _ v θ hθ
    have := congrArg (TranslateRing.eval v hθ) hP
    rwa [map_mul, map_pow, TranslateRing.eval, IsLocalization.Away.lift_eq,
      IsLocalization.Away.lift_eq, eval₂_genericDiscr] at this
  have hP0 : P.map ψ ≠ 0 := fun h0 => by
    have h1 := hval ψ hθ
    rw [show TranslateRing.eval ψ hθ (fT h) = f h from DFunLike.congr_fun hfT h, coe_eval₂Hom,
      eval₂_eq_eval_map, h0, map_zero] at h1
    exact mul_ne_zero hf (pow_ne_zero N hθ.ne_zero) h1
  obtain ⟨x, hx⟩ := exists_rat_eval_ne_zero
    (mul_ne_zero hP0 (genericDiscr_ne_zero (m := m) (L := Fin g ⊕ Fin g ⊕ Fin n) (0 : Fin n) K))
  rw [map_mul, mul_ne_zero_iff, ← eval₂_eq_eval_map] at hx
  have hd : IsUnit (TranslateVar.discr fun w => (x w : K)) :=
    (eval₂_genericDiscr (0 : Fin n) K (RingHom.id K) fun w => (x w : K)) ▸ (IsUnit.mk0 _ hx.2)
  have hd' : IsUnit (TranslateVar.discr fun w => algebraMap ℚ B (x w)) :=
    isUnit_discr_algebraMap hd
  refine ⟨MatrixAut.conj (GeneralLinearGroup.map (TranslateRing.eval (RingHom.id B) hd') aT),
    ((TranslateRing.eval (RingHom.id B) hd').comp fT.toRingHom).toRatAlgHom, ?_, ?_⟩
  · refine FramedMatrices.isTranslate_iff.1 ?_
    have e1 : (fun q => GeneralLinearGroup.map (TranslateRing.eval (RingHom.id B) hd')
        ((y.map (algebraMap B _)).family q)) = y.family := funext fun q => by
      rw [FramedMatrices.family_map]
      ext i j
      exact TranslateRing.eval_algebraMap _ hd' _
    have h1 := haT.map (TranslateRing.eval (RingHom.id B) hd')
    rwa [e1, ← funext (FramedMatrices.family_map _ _)] at h1
  · have hψ : (fun w => ψ (algebraMap ℚ B (x w))) = fun w => (x w : K) :=
      funext fun w => (map_ratCast (ψ.comp (algebraMap ℚ B)) (x w))
    have hd'' : IsUnit (TranslateVar.discr fun w => ψ (algebraMap ℚ B (x w))) := hψ ▸ hd
    have h1 := hval ψ hd''
    refine ne_of_eq_of_ne (map_eval ψ (RingHom.id B) hd' hd'' (fT h)) fun h0 => hx.1 ?_
    rw [show TranslateRing.eval ψ hd'' (fT h) = 0 from h0, zero_mul, hψ] at h1
    exact h1.symm

/-- An open part of an open part of a spectrum, on field-valued points. -/
theorem exists_away_away {B : CommAlgCat.{0} ℚ} {f : B} (f' : Localization.Away f) :
    ∃ c : B, ∀ (K : CommAlgCat.{0} ℚ) (_ : IsField K) (φ : B ⟶ K), φ.hom c ≠ 0 ↔
      ∃ φ' : .of ℚ (Localization.Away f) ⟶ K, toAway f ≫ φ' = φ ∧ φ'.hom f' ≠ 0 := by
  obtain ⟨N, b, hb⟩ := IsLocalization.Away.surj f f'
  refine ⟨f * b, fun K hK φ => ?_⟩
  let _ := hK.toField
  have key : ∀ φ' : CommAlgCat.of ℚ (Localization.Away f) ⟶ K, toAway f ≫ φ' = φ →
      φ'.hom f' * φ.hom f ^ N = φ.hom b := fun φ' h => by
    have h1 (x : B) : φ'.hom (algebraMap B _ x) = φ.hom x := congrArg (fun g => g.hom x) h
    rw [← h1, ← h1, ← map_pow, ← map_mul, hb]
  rw [map_mul, mul_ne_zero_iff]
  constructor
  · rintro ⟨hf, hb⟩
    refine ⟨awayLift φ (IsUnit.mk0 _ hf), toAway_awayLift _ _, fun h0 => hb ?_⟩
    rw [← key _ (toAway_awayLift φ (IsUnit.mk0 _ hf)), h0, zero_mul]
  · rintro ⟨φ', h, hf'⟩
    have hf : φ.hom f ≠ 0 := fun h0 => by
      have h1 := (isUnit_toAway f).map φ'.hom
      rw [show φ'.hom ((toAway f).hom f) = φ.hom f from congrArg (fun g => g.hom f) h, h0] at h1
      exact h1.ne_zero rfl
    exact ⟨hf, key φ' h ▸ mul_ne_zero hf' (pow_ne_zero N hf)⟩

/-- Framed representations of which, after a field extension, a translate has matrices with
`h ≠ 0`. -/
def HasMatrices (h : FramedMatrices.Ring m g n) {K : CommAlgCat.{0} ℚ}
    (x : (framedPoints m g n).obj K) : Prop :=
  ∃ (L : CommAlgCat.{0} ℚ) (_ : IsField L) (i : K ⟶ L) (f : FramedMatrices.Ring m g n →ₐ[ℚ] L)
    (b : (projectiveLinear m).obj L), f h ≠ 0 ∧ b • (framedPoints m g n).map i x =
      framedPoint ((FramedMatrices.universal m g n).map f.toRingHom).representation

/-- The action of `PGL_m` on framed representations is that on the scheme of them. -/
theorem smul_framedPoint {R : CommAlgCat.{0} ℚ} (b : (projectiveLinear m).obj R)
    (r : (framedReps m g n).obj R) :
    b • (id ((toZariskiSheaf (framedReps m g n)).app R r) : (framedPoints m g n).obj R) =
      (toZariskiSheaf (framedReps m g n)).app R (b • r) :=
  ZariskiSection.ext (F := framedReps m g n)
    (funext fun q => (framedReps_map_smul (toAtPrime q) b r).symm)

variable [NeZero m] [NeZero n]

/-- Near a point where a translate of a framed representation has matrices with `h ≠ 0` they
exist. -/
theorem exists_forall_hasMatrices_app {h : FramedMatrices.Ring m g n} {B : CommAlgCat.{0} ℚ}
    (r : (framedReps m g n).obj B) {K : CommAlgCat.{0} ℚ} (hK : IsField K) (φ : B ⟶ K)
    (H : HasMatrices h ((toZariskiSheaf (framedReps m g n)).app K ((framedReps m g n).map φ r))) :
    ∃ c : B, φ.hom c ≠ 0 ∧ ∀ (K' : CommAlgCat.{0} ℚ) (_ : IsField K') (φ' : B ⟶ K'),
      φ'.hom c ≠ 0 → HasMatrices h
        ((toZariskiSheaf (framedReps m g n)).app K' ((framedReps m g n).map φ' r)) := by
  obtain ⟨L, hL, i, f, b, hf, hb⟩ := H
  have := hL.nontrivial
  have : CharZero L := algebraRat.charZero L
  obtain ⟨f₁, hf₁, y, hy⟩ := FramedMatrices.exists_representation_away r
    (GeometricSpace.kernel hK φ)
  let φ₁ : CommAlgCat.of ℚ (Localization.Away f₁) ⟶ K := awayLift φ
    (let ⟨z, hz⟩ := hK.mul_inv_cancel hf₁; IsUnit.of_mul_eq_one z hz)
  have hφ₁ : toAway f₁ ≫ φ₁ = φ := toAway_awayLift _ _
  have hr : (framedReps m g n).map i ((framedReps m g n).map φ r) =
      (y.map (φ₁ ≫ i).hom.toRingHom).representation := by
    rw [← hφ₁, ← Functor.map_comp_apply, Category.assoc, Functor.map_comp_apply]
    exact (congrArg _ hy.symm).trans (FramedMatrices.framedReps_map_representation (φ₁ ≫ i) y)
  obtain ⟨b', f', hb', hf'⟩ := exists_rational_translate y hL (φ₁ ≫ i).hom.toRingHom
    (f := f.toRingHom) (b := b) (h := h) (by
      have : IsLocalRing L := @Field.instIsLocalRing _ hL.toField
      refine ZariskiSection.injective_app (framedReps m g n) (Eq.trans ?_ hb)
      refine (smul_framedPoint b _).symm.trans (congrArg (b • ·) ?_)
      rw [← hr]
      exact NatTrans.naturality_apply _ i _) hf
  obtain ⟨c, hc⟩ := exists_away_away (f' h)
  refine ⟨c, (hc K hK φ).2 ⟨φ₁, hφ₁, fun h0 => hf' ?_⟩, fun K' hK' φ' hφ' => ?_⟩
  · exact (congrArg i.hom h0).trans (map_zero _)
  · obtain ⟨φ₂, rfl, h2⟩ := (hc K' hK' φ').1 hφ'
    refine ⟨K', hK', 𝟙 K', φ₂.hom.comp f', ((projectiveLinear m).map φ₂).hom b', h2, ?_⟩
    refine (congrArg (((projectiveLinear m).map φ₂).hom b' • ·)
      (Functor.map_id_apply (framedPoints m g n) _ _)).trans ?_
    refine (smul_framedPoint _ _).trans (congrArg ((toZariskiSheaf (framedReps m g n)).app K') ?_)
    rw [Functor.map_comp_apply]
    refine (congrArg (fun r => ((projectiveLinear m).map φ₂).hom b' • (framedReps m g n).map φ₂ r)
      hy.symm).trans ((framedReps_map_smul φ₂ b' _).symm.trans ?_)
    exact (congrArg ((framedReps m g n).map φ₂) hb').trans
      (FramedMatrices.framedReps_map_representation φ₂ _)

/-- Near a point where a translate of a point of the scheme of framed representations has matrices
with `h ≠ 0` they exist. -/
theorem exists_forall_hasMatrices {h : FramedMatrices.Ring m g n} {B : CommAlgCat.{0} ℚ}
    (x : (framedPoints m g n).obj B) {K : CommAlgCat.{0} ℚ} (hK : IsField K) (φ : B ⟶ K)
    (H : HasMatrices h ((framedPoints m g n).map φ x)) :
    ∃ c : B, φ.hom c ≠ 0 ∧ ∀ (K' : CommAlgCat.{0} ℚ) (_ : IsField K') (φ' : B ⟶ K'),
      φ'.hom c ≠ 0 → HasMatrices h ((framedPoints m g n).map φ' x) := by
  obtain ⟨x', rfl⟩ : ∃ x' : (zariskiSheaf (framedReps m g n)).obj B, x' = x := ⟨x, rfl⟩
  obtain ⟨f, hf, r, hr, -⟩ := ZariskiSection.exists_map_toAway_eq x' (GeometricSpace.kernel hK φ)
  let φ₁ : CommAlgCat.of ℚ (Localization.Away f) ⟶ K := awayLift φ
    (let ⟨z, hz⟩ := hK.mul_inv_cancel hf; IsUnit.of_mul_eq_one z hz)
  have hφ₁ : toAway f ≫ φ₁ = φ := toAway_awayLift _ _
  have key {K' : CommAlgCat.{0} ℚ} (φ' : CommAlgCat.of ℚ (Localization.Away f) ⟶ K') :
      (zariskiSheaf (framedReps m g n)).map (toAway f ≫ φ') x' =
        (toZariskiSheaf (framedReps m g n)).app K' ((framedReps m g n).map φ' r) := by
    rw [Functor.map_comp_apply, hr, NatTrans.naturality_apply]
  have hk {K' : CommAlgCat.{0} ℚ} (φ' : CommAlgCat.of ℚ (Localization.Away f) ⟶ K') :
      HasMatrices h ((framedPoints m g n).map (toAway f ≫ φ') x') ↔ HasMatrices h
        ((toZariskiSheaf (framedReps m g n)).app K' ((framedReps m g n).map φ' r)) :=
    iff_of_eq (congrArg (HasMatrices h) (key φ'))
  obtain ⟨c', hc', H'⟩ := exists_forall_hasMatrices_app r hK φ₁ ((hk φ₁).1 (hφ₁.symm ▸ H))
  obtain ⟨c, hc⟩ := exists_away_away c'
  refine ⟨c, (hc K hK φ).2 ⟨φ₁, hφ₁, hc'⟩, fun K' hK' φ' hφ' => ?_⟩
  obtain ⟨φ₂, rfl, h2⟩ := (hc K' hK' φ').1 hφ'
  exact (hk φ₂).2 (H' K' hK' φ₂ h2)

/-- The part of the scheme of framed representations where a translate has matrices with `h ≠ 0`. -/
def matricesLocus (h : FramedMatrices.Ring m g n) : Subfunctor (framedPoints m g n) where
  obj R := {x | ∀ (K : CommAlgCat.{0} ℚ) (_ : IsField K) (φ : R ⟶ K),
    HasMatrices h ((framedPoints m g n).map φ x)}
  map {R S} f x hx K hK φ := by
    rw [← Functor.map_comp_apply]
    exact hx K hK (f ≫ φ)

/-- This part is open. -/
theorem isOpenSub_matricesLocus (h : FramedMatrices.Ring m g n) :
    GeometricSpace.IsOpenSub (matricesLocus h) := by
  intro B x
  let s : Set B := {c | ∀ (K : CommAlgCat.{0} ℚ) (_ : IsField K) (φ : B ⟶ K), φ.hom c ≠ 0 →
    HasMatrices h ((framedPoints m g n).map φ x)}
  refine ⟨Ideal.span s, fun A f => ⟨fun hx => by_contra fun hne => ?_, fun hs K hK φ => ?_⟩⟩
  · obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
    have hK : IsField (A ⧸ M) := (Ideal.Quotient.maximal_ideal_iff_isField_quotient M).1 hM
    let q : A ⟶ .of ℚ (A ⧸ M) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ ℚ M)
    obtain ⟨c, hc, hcs⟩ := exists_forall_hasMatrices x hK (f ≫ q) (by
      rw [Functor.map_comp_apply]
      exact hx _ hK q)
    exact hc (Ideal.Quotient.eq_zero_iff_mem.2
      (hle (Ideal.mem_map_of_mem f.hom (Ideal.subset_span hcs))))
  · obtain ⟨c, hcs, hc⟩ : ∃ c ∈ s, φ.hom (f.hom c) ≠ 0 := by
      by_contra! h0
      have h1 : Ideal.map f.hom (Ideal.span s) ≤ RingHom.ker φ.hom :=
        Ideal.map_le_iff_le_comap.2 (Ideal.span_le.2 h0)
      have := hK.nontrivial
      exact RingHom.ker_ne_top φ.hom (top_le_iff.1 (hs ▸ h1))
    rw [← Functor.map_comp_apply]
    exact hcs K hK (f ≫ φ) hc

/-- **Dense parts of the scheme of framed representations.**  A dense part that is stable under
`PGL_m` contains framed representations with matrices in every nonempty open part `h ≠ 0` of the
scheme of matrices. -/
theorem exists_universal_map_mem_of_dense {V : Subfunctor (framedPoints m g n)}
    (hsmul : ∀ (R : CommAlgCat.{0} ℚ) (b : (projectiveLinear m).obj R)
      (x : (framedPoints m g n).obj R), x ∈ V.obj R → b • x ∈ V.obj R)
    (hV : Dense (FunctorOfPoints.geometricSet V)) {h : FramedMatrices.Ring m g n}
    (hh : ¬ IsNilpotent h) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra ℚ K) (f : FramedMatrices.Ring m g n →ₐ[ℚ] K),
      f h ≠ 0 ∧ framedPoint ((FramedMatrices.universal m g n).map f.toRingHom).representation ∈
        V.obj (.of ℚ K) := by
  obtain ⟨f, hf⟩ := exists_algHom_complex_ne_zero hh
  have hmem : framedPoint ((FramedMatrices.universal m g n).map f.toRingHom).representation ∈
      (matricesLocus h).obj (.of ℚ ℂ) := fun K hK φ => by
    have := hK.nontrivial
    refine ⟨K, hK, 𝟙 K, φ.hom.comp f, 1, ((IsUnit.mk0 _ hf).map φ.hom).ne_zero, ?_⟩
    rw [one_smul, Functor.map_id_apply]
    exact (NatTrans.naturality_apply (toZariskiSheaf (framedReps m g n)) φ _).symm.trans
      (congrArg _ (FramedMatrices.framedReps_map_representation φ _))
  obtain ⟨⟨⟨K, hK⟩, x⟩, hx, hxV⟩ := GeometricSpace.dense_geometricSet_iff.1 hV (matricesLocus h)
    (isOpenSub_matricesLocus h) ⟨⟨⟨.of ℚ ℂ, Field.toIsField ℂ⟩, _⟩, hmem⟩
  obtain ⟨L, hL, i, f', b, hf', hb⟩ := hx K hK (𝟙 K)
  refine ⟨L, hL.toField, L.algebra, f', hf', ?_⟩
  rw [Functor.map_id_apply] at hb
  exact (congrArg (· ∈ V.obj L) hb).mp (hsmul L b _ (V.map i hxV))

end FockGoncharov
