import Canon.Lemmas.FreeFermion.RealBundlePhases

/-!
# The monoid of Real bundles

Classes of Real bundles under Whitney sum form a commutative monoid, with the trivial bundles with
standard conjugation among them. Equality in `KR` is stable isomorphism, and over a compact
Hausdorff space every class is that of a bundle less a trivial one.

## Main definitions

* `FurtherTheory.KPair.RealVect`: isomorphism classes of Real bundles.
* `FurtherTheory.KPair.oneReal`: the trivial Real bundle with coordinates in a finite type.

## Main results

* `FurtherTheory.KPair.KR_of_eq_iff`: equality of classes is stable isomorphism.
* `FurtherTheory.KPair.exists_real_complement`: complements.
* `FurtherTheory.KPair.exists_KR_eq_sub`: classes as differences.
-/

noncomputable section

namespace FurtherTheory.KPair

open FreeFermion KTheory Matrix Bundle Topology
open Algebra (GrothendieckAddGroup)

variable {X W : RealSpace} {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]
  [Fintype k] [DecidableEq k]

/-- Complex conjugation of coordinates as a representation. -/
def stdRep (k : Type) [Fintype k] [DecidableEq k] : Rep (timeSymm 1) k where
  U _ := 1
  unitary _ := by simp
  sq_mul _ := by simp
  comm _ _ := by simp

/-- The identity is a symmetric field for conjugation. -/
theorem projField_one (X : RealSpace) (k : Type) [Fintype k] [DecidableEq k] :
    ProjField (stdRep k) (RealPhases.act X) fun _ : X.carrier => (1 : Matrix k k ℂ) :=
  ⟨continuous_const, fun _ => isHermitian_one, fun _ => Matrix.one_mul 1,
    fun _ _ => by simp [stdRep]⟩

/-- The trivial Real bundle with coordinates in `k`. -/
abbrev oneReal (X : RealSpace) (k : Type) [Fintype k] [DecidableEq k] : RealBundle X :=
  RealPhases.fieldBundle (projField_one X k)

/-- Isomorphism of Real bundles is transitive. -/
theorem isomorphic_trans {ξ η ζ : RealBundle X} (h : ξ.Isomorphic η) (h' : η.Isomorphic ζ) :
    ξ.Isomorphic ζ := by
  obtain ⟨f, f₁, f₂, f₃⟩ := h
  obtain ⟨g, g₁, g₂, g₃⟩ := h'
  exact ⟨fun x => (f x).trans (g x), g₁.comp f₁, f₂.comp g₂,
    fun e v => by simp only [LinearEquiv.trans_apply, f₃, g₃]⟩

/-- Isomorphism of Real bundles as a setoid. -/
def realSetoid (X : RealSpace) : Setoid (RealBundle X) where
  r := RealBundle.Isomorphic
  iseqv := ⟨fun _ => ⟨fun _ => LinearEquiv.refl ℂ _, continuous_id, continuous_id, fun _ _ => rfl⟩,
    RealBundle.Isomorphic.inverse, isomorphic_trans⟩

/-- Isomorphism classes of Real bundles. -/
def RealVect (X : RealSpace) : Type 1 := Quotient (realSetoid X)

/-- The class of a Real bundle. -/
def RealVect.mk (ξ : RealBundle X) : RealVect X := Quotient.mk (realSetoid X) ξ

/-- Whitney sums respect isomorphism. -/
theorem whitneySum_congr {ξ ξ' η η' : RealBundle X} (h : ξ.Isomorphic ξ') (h' : η.Isomorphic η') :
    (ξ.whitneySum η).Isomorphic (ξ'.whitneySum η') := by
  obtain ⟨f, f₁, f₂, f₃⟩ := h
  obtain ⟨g, g₁, g₂, g₃⟩ := h'
  have hs := fun a b : RealBundle X => RealBundle.sum_isInducing a.bundle b.bundle
  exact ⟨fun x => (f x).prodCongr (g x),
    (hs ξ' η').continuous_iff.2
      ((f₁.comp (continuous_fst.comp (hs ξ η).continuous)).prodMk
        (g₁.comp (continuous_snd.comp (hs ξ η).continuous))),
    (hs ξ η).continuous_iff.2
      ((f₂.comp (continuous_fst.comp (hs ξ' η').continuous)).prodMk
        (g₂.comp (continuous_snd.comp (hs ξ' η').continuous))),
    fun e v => Prod.ext (f₃ e v.1) (g₃ e v.2)⟩

instance (X : RealSpace) : Add (RealVect X) where
  add := Quotient.map₂ RealBundle.whitneySum fun _ _ h _ _ h' => whitneySum_congr h h'

instance (X : RealSpace) : Zero (RealVect X) where
  zero := RealVect.mk (oneReal X Empty)

/-- The bundle of rank zero is neutral. -/
theorem whitneySum_zero (ξ : RealBundle X) : (ξ.whitneySum (oneReal X Empty)).Isomorphic ξ := by
  have hs := RealBundle.sum_isInducing ξ.bundle (oneReal X Empty).bundle
  have hd := rangeBundle_isInducing (hc := (projField_one X Empty).continuous)
    (hP := (projField_one X Empty).idem)
  have : ∀ x, Subsingleton ((oneReal X Empty).bundle.E x) := fun x =>
    ⟨fun _ _ => Subtype.ext (funext fun i => i.elim)⟩
  refine ⟨fun x => LinearEquiv.ofLinearMap (LinearMap.fst ℂ _ _) (LinearMap.inl ℂ _ _)
    (LinearMap.ext fun _ => rfl) (LinearMap.ext fun v => Prod.ext rfl (Subsingleton.elim _ _)),
    continuous_fst.comp hs.continuous, hs.continuous_iff.2 (continuous_id.prodMk ?_),
    fun _ _ => rfl⟩
  exact hd.continuous_iff.2 (ξ.bundle.continuous_proj.prodMk (continuous_const (y := 0)))

/-- Whitney sums commute up to isomorphism. -/
theorem whitneySum_comm (ξ η : RealBundle X) :
    (ξ.whitneySum η).Isomorphic (η.whitneySum ξ) := by
  have h := fun a b : RealBundle X => RealBundle.sum_isInducing a.bundle b.bundle
  exact ⟨fun _ => LinearEquiv.prodComm ℂ _ _,
    (h η ξ).continuous_iff.2 ((continuous_snd.comp (h ξ η).continuous).prodMk
      (continuous_fst.comp (h ξ η).continuous)),
    (h ξ η).continuous_iff.2 ((continuous_snd.comp (h η ξ).continuous).prodMk
      (continuous_fst.comp (h η ξ).continuous)), fun _ _ => rfl⟩

/-- Whitney sums associate up to isomorphism. -/
theorem whitneySum_assoc (ξ η ζ : RealBundle X) :
    ((ξ.whitneySum η).whitneySum ζ).Isomorphic (ξ.whitneySum (η.whitneySum ζ)) := by
  have h := fun a b : RealBundle X => RealBundle.sum_isInducing a.bundle b.bundle
  have l := (h (ξ.whitneySum η) ζ).continuous
  have r := (h ξ (η.whitneySum ζ)).continuous
  have l' := (h ξ η).continuous.comp (continuous_fst.comp l)
  have r' := (h η ζ).continuous.comp (continuous_snd.comp r)
  exact ⟨fun _ => LinearEquiv.prodAssoc ℂ _ _ _,
    (h ξ _).continuous_iff.2 ((continuous_fst.comp l').prodMk ((h η ζ).continuous_iff.2
      ((continuous_snd.comp l').prodMk (continuous_snd.comp l)))),
    (h _ ζ).continuous_iff.2 (((h ξ η).continuous_iff.2
      ((continuous_fst.comp r).prodMk (continuous_fst.comp r'))).prodMk (continuous_snd.comp r')),
    fun _ _ => rfl⟩

instance (X : RealSpace) : AddCommMonoid (RealVect X) where
  add_assoc a b c := Quotient.inductionOn₃ a b c fun ξ η ζ =>
    Quotient.sound (whitneySum_assoc ξ η ζ)
  add_zero a := Quotient.inductionOn a fun ξ => Quotient.sound (whitneySum_zero ξ)
  zero_add a := Quotient.inductionOn a fun ξ =>
    Quotient.sound (isomorphic_trans (whitneySum_comm _ ξ) (whitneySum_zero ξ))
  add_comm a b := Quotient.inductionOn₂ a b fun ξ η => Quotient.sound (whitneySum_comm ξ η)
  nsmul := nsmulRec

/-- Classes in `KR` as classes in the group of differences of isomorphism classes. -/
def toDifferences (X : RealSpace) : KR X →+ GrothendieckAddGroup (RealVect X) :=
  KR.liftHom (fun ξ => GrothendieckAddGroup.of (RealVect.mk ξ)) fun ζ ξ η h => by
    rw [show RealVect.mk ζ = RealVect.mk ξ + RealVect.mk η from Quotient.sound h, map_add]

/-- Equal classes in `KR` are those of bundles that are isomorphic after adding one bundle. -/
theorem KR_of_eq_iff {ξ η : RealBundle X} :
    KR.of ξ = KR.of η ↔ ∃ γ, (ξ.whitneySum γ).Isomorphic (η.whitneySum γ) := by
  constructor
  · intro h
    have h' := congrArg (toDifferences X) h
    simp only [toDifferences, KR.liftHom_of] at h'
    obtain ⟨⟨c, hc'⟩, hc⟩ :=
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (RealVect X))).eq_iff_exists.1 h'
    induction c using Quotient.inductionOn with
    | _ γ =>
      exact ⟨γ, Quotient.exact (s := realSetoid X) (show RealVect.mk ξ + RealVect.mk γ =
        RealVect.mk η + RealVect.mk γ by
          rw [add_comm (RealVect.mk ξ), add_comm (RealVect.mk η)]; exact hc)⟩
  · rintro ⟨γ, h⟩
    have h₁ := KR.of_congr h
    rw [KR.of_add (show (ξ.whitneySum γ).Isomorphic (ξ.whitneySum γ) from
      (realSetoid X).iseqv.refl _),
      KR.of_add (show (η.whitneySum γ).Isomorphic (η.whitneySum γ) from
      (realSetoid X).iseqv.refl _)]
      at h₁
    exact add_right_cancel h₁

/-- Equal fields have isomorphic bundles. -/
theorem mk_fieldBundle_congr {R : Rep (timeSymm 1) n} {P Q : X.carrier → Matrix n n ℂ}
    (h : ProjField R (RealPhases.act X) P) (h' : ProjField R (RealPhases.act X) Q)
    (e : ∀ x, P x = Q x) :
    RealVect.mk (RealPhases.fieldBundle h) = RealVect.mk (RealPhases.fieldBundle h') := by
  obtain rfl : P = Q := funext e
  rfl

/-- Two blocks of coordinates give a sum of trivial bundles. -/
theorem mk_oneReal_sum :
    RealVect.mk (oneReal X (n ⊕ m)) = RealVect.mk (oneReal X n) + RealVect.mk (oneReal X m) := by
  have h := (projField_one X n).sum (projField_one X m)
  have e : (stdRep n).sum (stdRep m) = stdRep (n ⊕ m) :=
    Rep.ext (funext fun _ => fromBlocks_one)
  have h' : ProjField (stdRep (n ⊕ m)) (RealPhases.act X)
      fun _ => fromBlocks (1 : Matrix n n ℂ) 0 0 (1 : Matrix m m ℂ) := e ▸ h
  refine (mk_fieldBundle_congr (projField_one X (n ⊕ m)) h' fun _ => fromBlocks_one.symm).trans ?_
  refine Eq.trans ?_ (Quotient.sound (RealPhases.fieldBundle_sum (projField_one X n)
    (projField_one X m)))
  have key : ∀ (R : Rep (timeSymm 1) (n ⊕ m)) (_ : R = stdRep (n ⊕ m))
      (hR : ProjField R (RealPhases.act X)
        fun _ => fromBlocks (1 : Matrix n n ℂ) 0 0 (1 : Matrix m m ℂ)),
      RealVect.mk (RealPhases.fieldBundle h') = RealVect.mk (RealPhases.fieldBundle hR) := by
    rintro R rfl hR
    rfl
  exact key _ e _

/-- Trivial bundles pull back to trivial ones. -/
theorem pullback_oneReal (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w)) :
    (RealBundle.pullback f hf (oneReal X k)).Isomorphic (oneReal W k) :=
  RealPhases.pullback_fieldBundle f hf (projField_one X k) (projField_one W k)

/-- The class of a pulled-back bundle. -/
theorem KR_pullback_of (f : C(W.carrier, X.carrier)) (hf : ∀ w, f (W.conj w) = X.conj (f w))
    (ξ : RealBundle X) : KR.pullback f hf (KR.of ξ) = KR.of (RealBundle.pullback f hf ξ) := by
  simp [KR.pullback, KR.of]

/-- The change from exchanged conjugate coordinates `(v, w)` to the real and imaginary ones
`(v + w, i(w - v))`. -/
def swapBasis (n : Type) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  fromBlocks 1 1 ((-Complex.I) • 1) (Complex.I • 1)

/-- The inverse change of coordinates. -/
def swapBasisInv (n : Type) [DecidableEq n] : Matrix (n ⊕ n) (n ⊕ n) ℂ :=
  (2⁻¹ : ℂ) • fromBlocks 1 (Complex.I • 1) 1 ((-Complex.I) • 1)

/-- The two changes of coordinates are inverse. -/
theorem swapBasis_mul_inv : swapBasis n * swapBasisInv n = 1 := by
  simp only [swapBasis, swapBasisInv, Matrix.mul_smul, fromBlocks_multiply, Matrix.mul_one,
    fromBlocks_smul, ← fromBlocks_one, smul_smul, ← add_smul]
  have h2 : (2⁻¹ : ℂ) + 2⁻¹ = 1 := by norm_num
  congr 1 <;> simp [mul_assoc, Complex.I_mul_I, h2]

/-- The change of coordinates turns the exchange into conjugation. -/
theorem stdRep_swapBasis :
    1 * cj true (swapBasis n) = swapBasis n * fromBlocks 0 1 1 0 ∧
      fromBlocks 0 1 1 0 * cj true (swapBasisInv n) = swapBasisInv n * 1 := by
  constructor
  · rw [Matrix.one_mul, swapBasis, fromBlocks_multiply]
    ext (i | i) (j | j) <;> simp [cj, Matrix.one_apply, apply_ite (starRingEnd ℂ), neg_ite]
  · rw [Matrix.mul_one, swapBasisInv]
    ext (i | i) (j | j) <;>
      simp [cj, Matrix.one_apply, apply_ite (starRingEnd ℂ), Matrix.mul_apply, Fintype.sum_sum_type,
        Complex.conj_ofNat]

variable [CompactSpace X.carrier] [T2Space X.carrier]

/-- Over a compact Hausdorff space every Real bundle is a summand of a trivial one. -/
theorem exists_real_complement (ξ : RealBundle X) :
    ∃ (η : RealBundle X) (N : Type) (_ : Fintype N) (_ : DecidableEq N),
      RealVect.mk ξ + RealVect.mk η = RealVect.mk (oneReal X N) := by
  obtain ⟨N, ⟨e₀⟩⟩ := exists_embedding ξ.bundle
  have he := RealPhases.isEquivariant_realEmbedding ξ e₀
  set e := RealPhases.realEmbedding ξ e₀ with hee
  have hP := Embedding.projField (RealPhases.bundleAct_surjective ξ) he
  set R := RealPhases.swapRep (Fin N)
  have hQ : ProjField R (RealPhases.act X) fun x => 1 - e.proj x :=
    ⟨continuous_const.sub hP.continuous, fun x => isHermitian_one.sub (hP.herm x),
      fun x => by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
          hP.idem]
        simp,
      fun i x => by
        rw [cj_sub, cj_one, Matrix.mul_sub, hP.equiv, Matrix.sub_mul, Matrix.mul_one,
          Matrix.one_mul]⟩
  refine ⟨RealPhases.fieldBundle hQ, (Fin N ⊕ Fin N), inferInstance, inferInstance, ?_⟩
  have hξ : RealVect.mk ξ = RealVect.mk (RealPhases.fieldBundle hP) :=
    Quotient.sound ⟨fun x => e.rangeEquiv x, e.continuous_rangeEquiv.1, e.continuous_rangeEquiv.2,
      fun {x y} h v => Subtype.ext (by subst h; exact he () x v)⟩
  have hone : ProjField R (RealPhases.act X)
      fun _ => (1 : Matrix (Fin N ⊕ Fin N) (Fin N ⊕ Fin N) ℂ) :=
    ⟨continuous_const, fun _ => isHermitian_one, fun _ => Matrix.one_mul 1, fun _ _ => by simp⟩
  have hsum : RealVect.mk ξ + RealVect.mk (RealPhases.fieldBundle hQ) =
      RealVect.mk (RealPhases.fieldBundle hone) := by
    rw [hξ]
    refine Eq.trans (Eq.symm (Quotient.sound (RealPhases.fieldBundle_sum hP hQ)))
      (Quotient.sound (RealPhases.fieldBundle_iso (a := fun x => fromCols (e.proj x) (1 - e.proj x))
        (b := fun x => fromRows (e.proj x) (1 - e.proj x)) _ hone ?_))
    have hq : ∀ x, (1 - e.proj x) * (1 - e.proj x) = 1 - e.proj x := hQ.idem
    refine ⟨?_, ?_, fun x => ⟨Matrix.one_mul _, ?_⟩, fun x => ⟨?_, Matrix.mul_one _⟩,
      fun x => ?_, fun x => ?_, fun i x => ?_, fun i x => ?_⟩
    · exact continuous_pi fun a => continuous_pi fun b => by
        rcases b with b | b
        · exact (continuous_apply b).comp ((continuous_apply a).comp hP.continuous)
        · exact (continuous_apply b).comp ((continuous_apply a).comp hQ.continuous)
    · exact continuous_pi fun a => continuous_pi fun b => by
        rcases a with a | a
        · exact (continuous_apply b).comp ((continuous_apply a).comp hP.continuous)
        · exact (continuous_apply b).comp ((continuous_apply a).comp hQ.continuous)
    · rw [fromCols_mul_fromBlocks, hP.idem, hq]; simp
    · rw [fromBlocks_mul_fromRows, hP.idem, hq]; simp
    · rw [fromRows_mul_fromCols, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
        hP.idem, hq]
      simp
    · rw [fromCols_mul_fromRows, hP.idem, hq, add_sub_cancel]
    · show R.U i * cj true (fromCols (e.proj x) (1 - e.proj x)) = _
      rw [cj_true, fromCols_map, mul_fromCols]
      show _ = fromCols _ _ * fromBlocks (R.U i) 0 0 (R.U i)
      rw [fromCols_mul_fromBlocks]
      simp only [Matrix.mul_zero, add_zero, zero_add]
      exact congrArg₂ fromCols (hP.equiv i x) (hQ.equiv i x)
    · show fromBlocks (R.U i) 0 0 (R.U i) * cj true (fromRows (e.proj x) (1 - e.proj x)) = _
      rw [cj_true, fromRows_map, fromBlocks_mul_fromRows, fromRows_mul]
      simp only [Matrix.zero_mul, add_zero, zero_add]
      exact congrArg₂ fromRows (hP.equiv i x) (hQ.equiv i x)
  refine hsum.trans (Quotient.sound ?_)
  exact RealPhases.fieldBundle_iso (a := fun _ => swapBasis (Fin N))
    (b := fun _ => swapBasisInv (Fin N)) hone (projField_one X _)
    ⟨continuous_const, continuous_const, fun _ => ⟨Matrix.one_mul _, Matrix.mul_one _⟩,
      fun _ => ⟨Matrix.one_mul _, Matrix.mul_one _⟩,
      fun _ => mul_eq_one_comm.1 swapBasis_mul_inv, fun _ => swapBasis_mul_inv,
      fun _ _ => stdRep_swapBasis.1, fun _ _ => stdRep_swapBasis.2⟩

/-- Over a compact Hausdorff space every class is that of a bundle less a trivial one. -/
theorem exists_KR_eq_sub (a : KR X) :
    ∃ (ξ : RealBundle X) (N : Type) (_ : Fintype N) (_ : DecidableEq N),
      a = KR.of ξ - KR.of (oneReal X N) := by
  have hsub : ∃ ξ η : RealBundle X, a = KR.of ξ - KR.of η := by
    induction a using QuotientAddGroup.induction_on with
    | H a =>
      induction a using FreeAbelianGroup.induction_on' with
      | zero => exact ⟨oneReal X Empty, oneReal X Empty, (sub_self _).symm⟩
      | pure ξ =>
        refine ⟨ξ.whitneySum (oneReal X Empty), oneReal X Empty, ?_⟩
        rw [KR.of_add ((realSetoid X).iseqv.refl _), add_sub_cancel_right]
        rfl
      | neg a ha =>
        obtain ⟨ξ, η, h⟩ := ha
        exact ⟨η, ξ, by rw [QuotientAddGroup.mk_neg, h, neg_sub]⟩
      | add a b ha hb =>
        obtain ⟨ξ, η, h⟩ := ha
        obtain ⟨ξ', η', h'⟩ := hb
        refine ⟨ξ.whitneySum ξ', η.whitneySum η', ?_⟩
        rw [QuotientAddGroup.mk_add, h, h', KR.of_add ((realSetoid X).iseqv.refl _),
          KR.of_add ((realSetoid X).iseqv.refl _)]
        abel
  obtain ⟨ξ, η, rfl⟩ := hsub
  obtain ⟨η', N, _, _, hN⟩ := exists_real_complement η
  refine ⟨ξ.whitneySum η', N, inferInstance, inferInstance, ?_⟩
  rw [KR.of_add (Quotient.exact (s := realSetoid X) hN.symm),
    KR.of_add ((realSetoid X).iseqv.refl _)]
  exact (add_sub_add_right_eq_sub _ _ _).symm

end FurtherTheory.KPair

end
