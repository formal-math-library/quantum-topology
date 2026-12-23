import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Perverse.Points
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# The translates of an open part of a variety

The translates of an open part of a variety under the action of an affine algebraic group form an
open substack of the quotient. So the variety over an irreducible closed substack is irreducible, if
the group is connected.

## Main results

* `FurtherNotions.WebsterWilliamson.exists_openPart_of_forall_field`: open substacks and points with
  values in fields.
* `FurtherNotions.WebsterWilliamson.exists_translates`: the translates.
* `FurtherNotions.WebsterWilliamson.isIrreducibleComplement_openPreimage_fromSpace`: irreducibility.
-/

open TensorProduct WebsterWilliamson QuotientStack

namespace FurtherNotions.WebsterWilliamson

variable {k : Type} [Field k] {S : QuotientStack k}

/-- A subset of the points with values in fields gives an open substack, if the group preserves it
and its preimages in spectra are open. -/
theorem exists_openPart_of_forall_field
    {P : ∀ (L : Type) [Field L] [Algebra k L], S.Points L → Prop}
    (hP : ∀ (L : Type) [Field L] [Algebra k L] (t : S.Group L) (x : S.Points L),
      P L x → P L (t • x))
    (h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), ∃ I : Ideal A,
      ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L), P L (mapPoint f x) ↔ I.map f = ⊤) :
    ∃ U : OpenPart S, ∀ (L : Type) [Field L] [Algebra k L] (x : S.Points L),
      x ∈ U.1 L ↔ P L x := by
  refine ⟨⟨fun A _ _ ↦ ⟨{x | ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L),
    P L (mapPoint f x)}, fun t x hx L _ _ f ↦ ?_⟩, fun A _ _ x ↦ ?_⟩, fun L _ _ x ↦
      ⟨fun hx ↦ mapPoint_id x ▸ hx L (.id k L), fun hx M _ _ f ↦ ?_⟩⟩
  · rw [mapPoint_smul]
    exact hP L _ _ (hx L f)
  · obtain ⟨I, hI⟩ := h A x
    refine ⟨I, fun B _ _ f ↦ ⟨fun hx ↦ by_contra fun h' ↦ ?_, fun h' L _ _ g ↦ ?_⟩⟩
    · obtain ⟨M, hM, hM'⟩ := Ideal.exists_le_maximal _ h'
      let := Ideal.Quotient.field M
      have hx := hx (B ⧸ M) (Ideal.Quotient.mkₐ k M)
      rw [← mapPoint_comp, hI, ← Ideal.map_mapₐ] at hx
      exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 (hM'.trans
        (Ideal.Quotient.mkₐ_ker k M).ge)).symm.trans hx)
    · rw [← mapPoint_comp, hI, ← Ideal.map_mapₐ, h', Ideal.map_top]
  · obtain ⟨I, hI⟩ := h L x
    have h₁ := (hI L (.id k L)).1 ((mapPoint_id x).symm ▸ hx)
    rw [hI, ← Ideal.map_top f, ← h₁]
    exact congrArg (Ideal.map f) (Ideal.map_id I).symm

/-- Let two maps from a ring to fields have the same kernel. Then the fields have a common
extension. -/
theorem exists_comp_eq_comp {A L M : Type} [CommRing A] [Algebra k A] [Field L] [Algebra k L]
    [Field M] [Algebra k M] {f : A →ₐ[k] L} {g : A →ₐ[k] M}
    (h : RingHom.ker f.toRingHom = RingHom.ker g.toRingHom) :
    ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (a : L →ₐ[k] K) (b : M →ₐ[k] K),
      a.comp f = b.comp g := by
  let P := RingHom.ker f.toRingHom
  have : P.IsPrime := RingHom.ker_isPrime _
  have hf : P.primeCompl ≤ (IsUnit.submonoid L).comap f := fun a ha ↦ isUnit_iff_ne_zero.2 ha
  have hg : P.primeCompl ≤ (IsUnit.submonoid M).comap g := fun a ha ↦
    isUnit_iff_ne_zero.2 fun h' ↦ ha (h.ge h')
  let f' : P.ResidueField →ₐ[k] L := Ideal.ResidueField.liftₐ P f le_rfl hf
  let g' : P.ResidueField →ₐ[k] M := Ideal.ResidueField.liftₐ P g h.le hg
  let := f'.toAlgebra
  let := g'.toAlgebra
  have : IsScalarTower k P.ResidueField L := .of_algHom f'
  have : IsScalarTower k P.ResidueField M := .of_algHom g'
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (L ⊗[P.ResidueField] M)
  let q := Ideal.Quotient.mkₐ P.ResidueField m
  let i := q.comp (Algebra.TensorProduct.includeLeft : L →ₐ[P.ResidueField] _)
  let j := q.comp (Algebra.TensorProduct.includeRight : M →ₐ[P.ResidueField] _)
  refine ⟨_, Ideal.Quotient.field m, inferInstance, i.restrictScalars k, j.restrictScalars k,
    AlgHom.ext fun a ↦ ?_⟩
  have h₁ : f' (algebraMap A P.ResidueField a) = f a := Ideal.ResidueField.liftₐ_algebraMap ..
  have h₂ : g' (algebraMap A P.ResidueField a) = g a := Ideal.ResidueField.liftₐ_algebraMap ..
  exact (congrArg i h₁.symm).trans ((i.commutes _).trans ((j.commutes _).symm.trans
    (congrArg j h₂)))

variable {H : Type} [CommRing H] [Algebra k H] {g : S.Group H}
  (hg : ∀ (B : Type) [CommRing B] [Algebra k B] (y : S.Group B), ∃! f : H →ₐ[k] B, mapGroup f g = y)

include hg

/-- The translates of an open part of the space form an open substack. -/
theorem exists_translates (V : OpenPart S.spaceStack) : ∃ U : OpenPart S,
    V.1 ≤ (openPreimage S.fromSpace U).1 ∧ ∀ (L : Type) [Field L] [Algebra k L], ∀ x ∈ U.1 L,
      ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (j : L →ₐ[k] M) (t : S.Group M),
        (t • mapPoint j x : S.Points M) ∈ V.1 M := by
  let P (L : Type) [Field L] [Algebra k L] (x : S.Points L) : Prop :=
    ∃ (M : Type) (_ : Field M) (_ : Algebra k M) (j : L →ₐ[k] M) (t : S.Group M),
      (t • mapPoint j x : S.Points M) ∈ V.1 M
  suffices h : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A), ∃ I : Ideal A,
      ∀ (L : Type) [Field L] [Algebra k L] (f : A →ₐ[k] L), P L (mapPoint f x) ↔ I.map f = ⊤ by
    obtain ⟨U, hU⟩ := exists_openPart_of_forall_field (P := P) (fun L _ _ s x ⟨M, _, _, j, t, ht⟩ ↦
      ⟨M, _, _, j, t * (mapGroup j s)⁻¹, by rwa [mapPoint_smul, mul_smul, inv_smul_smul]⟩) h
    refine ⟨U, fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
      (hU L _).2 ⟨L, _, _, .id k L, 1, ?_⟩, fun L _ _ x ↦ (hU L x).1⟩
    have h₁ : ((1 : S.Group L) • mapPoint (.id k L) (mapPoint (S := S) f x) : S.Points L) =
      mapPoint (S := S) f x := by rw [one_smul, mapPoint_id]
    exact (congrArg (fun y : S.spaceStack.Points L ↦ y ∈ V.1 L) h₁).mpr (OpenPart.map f hx)
  intro A _ _ x
  let i₁ : A →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeLeft
  let i₂ : H →ₐ[k] A ⊗[k] H := Algebra.TensorProduct.includeRight
  let u : S.Points (A ⊗[k] H) := mapGroup (S := S) i₂ g • mapPoint (S := S) i₁ x
  have hu {C : Type} [CommRing C] [Algebra k C] (h : A ⊗[k] H →ₐ[k] C) :
      mapPoint (S := S) h u = mapGroup (h.comp i₂) g • mapPoint (h.comp i₁) x := by
    rw [mapPoint_smul, mapGroup_comp, mapPoint_comp]
  obtain ⟨J, hJ⟩ := V.2 (A ⊗[k] H) u
  have hO := PrimeSpectrum.isOpenMap_comap_algebraMap_tensorProduct_of_field (K := k) (A := A)
    (B := H) _ (PrimeSpectrum.isClosed_zeroLocus (J : Set (A ⊗[k] H))).isOpen_compl
  obtain ⟨I, hI⟩ := (PrimeSpectrum.isClosed_iff_zeroLocus_ideal _).1 hO.isClosed_compl
  refine ⟨I, fun L _ _ f ↦ ?_⟩
  let P : PrimeSpectrum A := ⟨RingHom.ker f.toRingHom, RingHom.ker_isPrime _⟩
  have hP : I.map f = ⊤ ↔ P ∈ PrimeSpectrum.comap (algebraMap A (A ⊗[k] H)) ''
      (PrimeSpectrum.zeroLocus (J : Set (A ⊗[k] H)))ᶜ := by
    rw [← not_not (a := _ ∈ _), ← Set.mem_compl_iff, hI]
    exact map_eq_top_iff_not_le_ker f.toRingHom I
  rw [hP]
  refine ⟨fun ⟨M, _, _, j, t, ht⟩ ↦ ?_, fun ⟨Q, hQ, hQP⟩ ↦ ?_⟩
  · obtain ⟨v, rfl, -⟩ := hg M t
    let h : A ⊗[k] H →ₐ[k] M := Algebra.TensorProduct.productMap (j.comp f) v
    have h₁ : h.comp i₁ = j.comp f := Algebra.TensorProduct.productMap_left _ _
    have h₂ : h.comp i₂ = v := Algebra.TensorProduct.productMap_right _ _
    have h₃ := hu h
    rw [h₁, h₂, mapPoint_comp] at h₃
    refine ⟨⟨RingHom.ker h.toRingHom, RingHom.ker_isPrime _⟩,
      (map_eq_top_iff_not_le_ker h.toRingHom J).1 ((hJ M h).1 (h₃ ▸ ht)),
        PrimeSpectrum.ext (Ideal.ext fun a ↦ ?_)⟩
    have h₄ : h (i₁ a) = j (f a) := congr($h₁ a)
    change h (i₁ a) = 0 ↔ f a = 0
    rw [h₄, map_eq_zero]
  · have := Q.2
    obtain ⟨M, _, _, m, hm⟩ := exists_ker_eq k Q.asIdeal
    have hfm : RingHom.ker f.toRingHom = RingHom.ker (m.comp i₁).toRingHom :=
      (congrArg PrimeSpectrum.asIdeal hQP.symm).trans (congrArg (Ideal.comap i₁) hm.symm)
    obtain ⟨K, _, _, a, b, hab⟩ := exists_comp_eq_comp hfm
    refine ⟨K, _, _, a, mapGroup ((b.comp m).comp i₂) g, ?_⟩
    have h₁ := hu (b.comp m)
    rw [AlgHom.comp_assoc b m i₁, ← hab, mapPoint_comp (S := S) a f] at h₁
    refine h₁ ▸ (hJ K (b.comp m)).2 ?_
    have h₂ : J.map m = ⊤ :=
      (map_eq_top_iff_not_le_ker m.toRingHom J).2 fun h ↦ hQ (h.trans_eq hm)
    rw [← Ideal.map_mapₐ, h₂, Ideal.map_top]

/-- Let the group of a quotient stack be connected. Then the variety over an irreducible closed
substack is irreducible. -/
theorem isIrreducibleComplement_openPreimage_fromSpace (hS : S.HasConnectedGroup) {U : OpenPart S}
    (hU : Adic.IsIrreducibleComplement U) :
    Adic.IsIrreducibleComplement (openPreimage S.fromSpace U) := by
  refine ⟨fun h ↦ hU.1 (top_le_iff.1 fun A _ _ (x : S.spaceStack.Points A) _ ↦
    (congrArg (fun P ↦ x ∈ P A) h).mpr trivial), fun V W h ↦ ?_⟩
  obtain ⟨V₁, hV, hV₁⟩ := exists_translates hg V
  obtain ⟨W₁, hW, hW₁⟩ := exists_translates hg W
  refine (hU.2 V₁ W₁ fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_).imp
    (fun h A _ _ x hx ↦ h A _ _ (hV A _ _ hx)) fun h A _ _ x hx ↦ h A _ _ (hW A _ _ hx)
  obtain ⟨M₁, _, _, j₁, t₁, h₁⟩ := hV₁ L _ (OpenPart.map f hx.1)
  obtain ⟨M₂, _, _, j₂, t₂, h₂⟩ := hW₁ L _ (OpenPart.map f hx.2)
  obtain ⟨M, _, _, a₁, a₂, ha⟩ := exists_comp_eq_comp (f := j₁) (g := j₂)
    (((RingHom.injective_iff_ker_eq_bot _).1 j₁.toRingHom.injective).trans
      ((RingHom.injective_iff_ker_eq_bot _).1 j₂.toRingHom.injective).symm)
  -- a point of `V` with a translate in `W`
  let p : S.Points M := mapPoint (a₁.comp j₁) (mapPoint f x)
  have hp₁ : mapPoint a₁ (t₁ • mapPoint j₁ (mapPoint f x)) = mapGroup a₁ t₁ • p := by
    rw [mapPoint_smul, ← mapPoint_comp]
  have hp₂ : mapPoint a₂ (t₂ • mapPoint j₂ (mapPoint f x)) = mapGroup a₂ t₂ • p := by
    rw [mapPoint_smul, ← mapPoint_comp, ← ha]
  obtain ⟨D, _, _, _, i, s, b₁, b₂, hb₁, hb₂, hs₁, hs₂⟩ :=
    hS M (mapGroup a₂ t₂ * (mapGroup a₁ t₁)⁻¹)
  -- a translate over a domain
  let z : S.Points D := s • mapPoint i (mapGroup a₁ t₁ • p)
  have hz₁ : mapPoint b₁ z = mapGroup a₁ t₁ • p := by
    rw [mapPoint_smul, hs₁, one_smul, ← mapPoint_comp, hb₁, mapPoint_id]
  have hz₂ : mapPoint b₂ z = mapGroup a₂ t₂ • p := by
    rw [mapPoint_smul, hs₂, ← mapPoint_comp, hb₂, mapPoint_id, mul_smul, inv_smul_smul]
  let c : D →ₐ[k] FractionRing D := IsScalarTower.toAlgHom k D _
  have key {V : OpenPart S.spaceStack} {b : D →ₐ[k] M} (hb : mapPoint (S := S) b z ∈ V.1 M) :
      mapPoint (S := S) c z ∈ V.1 (FractionRing D) := by
    obtain ⟨I, hI⟩ := V.2 D z
    refine (hI _ c).2 ((map_eq_top_iff_not_le_ker c.toRingHom I).2 fun h ↦ ?_)
    have h₁ : I ≤ RingHom.ker b := fun d hd ↦ by
      rw [(map_eq_zero_iff c (IsFractionRing.injective D (FractionRing D))).1 (h hd)]
      exact zero_mem _
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 h₁).symm.trans ((hI M b).1 hb))
  have h₃ : mapPoint c z ∈ U.1 (FractionRing D) := h (FractionRing D) _ _
    ⟨key (hz₁.symm ▸ hp₁ ▸ OpenPart.map a₁ h₁), key (hz₂.symm ▸ hp₂ ▸ OpenPart.map a₂ h₂)⟩
  rw [mapPoint_smul, SubMulAction.smul_mem_iff', ← mapPoint_comp] at h₃
  exact mem_of_mapPoint_mem _ (((U.1 M).smul_mem_iff' _).1 (mem_of_mapPoint_mem _ h₃))

end FurtherNotions.WebsterWilliamson
