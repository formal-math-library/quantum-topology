import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Codimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.AlgebraPoints
import Canon.Lemmas.StatementNotions.WebsterWilliamson.SchemePoints

/-!
# The points outside an open substack

Let the space of a quotient stack be the functor of points of an algebra. The points of the spectrum
outside an open substack are the zeros of an ideal.

The closed substacks of the stack of a closed braid where entries of the matrices of the crossings
vanish are irreducible, and their dimensions are known.

## Main results

* `FurtherNotions.WebsterWilliamson.setOf_notMem_isoAlgSpec`: the zeros of an ideal.
* `FurtherNotions.WebsterWilliamson.exists_space_iso`,
  `FurtherNotions.WebsterWilliamson.exists_complement_iso`: the dimensions for a closed braid.
* `FurtherNotions.WebsterWilliamson.exists_genericPoint`,
  `FurtherNotions.WebsterWilliamson.le_or_le_of_inf_le`: the irreducibility.
-/

open AlgebraicGeometry CategoryTheory PrimeSpectrum WebsterWilliamson QuotientStack braidStack
open StatementNotions.WebsterWilliamson

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] {S : QuotientStack k}

/-- The complement of an open substack in the spectrum of an algebra that corepresents the space. -/
theorem setOf_notMem_isoAlgSpec {A : CommAlgCat.{0} k} (h : S.space.CorepresentableBy A)
    {U : OpenPart S} {I : Ideal A} (hI : ∀ (B : Type) [CommRing B] [Algebra k B] (f : A →ₐ[k] B),
      mapPoint f (h.homEquiv (𝟙 A)) ∈ U.1 B ↔ I.map f = ⊤) :
    {x | ∀ (B : CommAlgCat.{0} k), ∀ y ∈ U.1 B,
      x ∉ Set.range ((isoAlgSpec h).hom.app B y).left} = zeroLocus (I : Set A) := by
  have key (B : CommAlgCat.{0} k) (f : A ⟶ B) (Q : PrimeSpectrum B) :
      ((isoAlgSpec h).hom.app B (h.homEquiv f)).left Q = comap f.hom.toRingHom Q :=
    congr(((algSpec (.of k)).map (Quiver.Hom.op $(h.homEquiv.symm_apply_apply f))).left Q)
  have hf (B : CommAlgCat.{0} k) (f : A ⟶ B) : h.homEquiv f ∈ U.1 B ↔ I.map f.hom = ⊤ := by
    rw [← hI B f.hom]
    exact .of_eq (congrArg (· ∈ U.1 B) (h.homEquiv_eq f))
  refine Set.Subset.antisymm (fun (P : PrimeSpectrum A) hP ↦ ?_) fun P hP B y hy ⟨Q, hQ⟩ ↦ ?_
  · have := P.2
    obtain ⟨L, _, _, g, hg⟩ := exists_ker_eq k P.asIdeal
    by_contra hPa
    exact hP (.of k L) _ ((hf (.of k L) (CommAlgCat.ofHom g)).2
      ((map_eq_top_iff_not_le_ker g.toRingHom I).2 fun h' ↦ hPa (h'.trans_eq hg)))
        ⟨(⊥ : PrimeSpectrum L), (key _ _ _).trans (PrimeSpectrum.ext hg)⟩
  · obtain ⟨f, rfl⟩ := h.homEquiv.surjective y
    have h' : I ≤ (comap f.hom.toRingHom Q).asIdeal := ((key _ _ _).symm.trans hQ).symm ▸ hP
    exact Q.2.ne_top (top_le_iff.1 (((hf B f).1 hy).ge.trans (Ideal.map_le_iff_le_comap.2 h')))

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

variable (w k) in
/-- The coordinate ring of a closed braid corepresents its space. -/
noncomputable def corepresentableByCoordinateRing :
    (braidStack w k).space.CorepresentableBy (.of k (CoordinateRing w k)) :=
  corepresentableByOfExistsUnique (universalPoint w k) fun B y ↦
    let ⟨f, hf, hf'⟩ := existsUnique_mapPoint (B := B) y
    ⟨CommAlgCat.ofHom f, hf, fun g hg ↦ CommAlgCat.hom_ext (hf' g.hom hg)⟩

variable (w k) in
/-- The dimension of the space of a closed braid. -/
theorem exists_space_iso :
    ∃ (X : Over (Spec (.of k))) (_ : (braidStack w k).space ≅ (algSpec (.of k)).rightOp ⋙
      yoneda.obj X), topologicalKrullDim X.left = (w.length * (n + 2) + n : ℕ) :=
  ⟨_, isoAlgSpec (corepresentableByCoordinateRing w k),
    (topologicalKrullDim_eq_ringKrullDim _).trans ringKrullDim_coordinateRing⟩

variable (k) in
/-- The open complement of the closed substack where the entries of the crossings in `S` vanish. -/
theorem exists_openPart_entries (S : Finset (Fin w.length)) : ∃ U : OpenPart (braidStack w k),
    ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤ := by
  obtain ⟨U, hU⟩ := exists_openPart (letter w k '' (S : Set (Fin w.length)))
  refine ⟨U, fun A _ _ x ↦ ?_⟩
  rw [hU, Set.image_image]
  rfl

/-- The dimension of the closed substack where the entries of the crossings in `S` vanish. -/
theorem exists_complement_iso {S : Finset (Fin w.length)} {U : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤) :
    ∃ (X : Over (Spec (.of k))) (e : (braidStack w k).space ≅ (algSpec (.of k)).rightOp ⋙
      yoneda.obj X), topologicalKrullDim {x | ∀ (A : CommAlgCat.{0} k), ∀ y ∈ U.1 A,
        x ∉ Set.range (e.hom.app A y).left} = (w.length * (n + 2) + n - S.card : ℕ) := by
  let I := Ideal.span ((entry · (universalPoint w k)) '' (S : Set (Fin w.length)))
  have hI (B : Type) [CommRing B] [Algebra k B] (f : CoordinateRing w k →ₐ[k] B) :
      mapPoint f ((corepresentableByCoordinateRing w k).homEquiv (𝟙 _)) ∈ U.1 B ↔ I.map f = ⊤ := by
    have h₀ : mapPoint f (universalPoint w k) ∈ U.1 B ↔ I.map f = ⊤ := by
      rw [hU, Ideal.map_span, ← Set.image_comp]
      simp_rw [entry_mapPoint]
      rfl
    exact (Iff.of_eq (congrArg (mapPoint f · ∈ U.1 B) (mapPoint_id (universalPoint w k)))).trans h₀
  obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) S
  have h := topologicalKrullDim_locus (A := CoordinateRing w k) hdet (fun a : S ↦ entryPlace a.1)
    Set.univ fun a ↦ iff_of_true ((hv a).2 a.2) trivial
  have h₁ : (fun a : S ↦ entryPlace a.1) '' Set.univ = entryPlace '' S := by
    ext
    simp
  rw [h₁, Nat.card_coe_set_eq, Set.ncard_compl, Set.ncard_image_of_injective _ injective_entryPlace,
    Set.ncard_coe_finset, card_place] at h
  have h₂ : zeroLocus (I : Set (CoordinateRing w k)) = {P | ∀ a : S, algebraMap
      (MvPolynomial (Place w) k) _ (.X (entryPlace a.1)) ∈ P.asIdeal ↔ a ∈ Set.univ} := by
    rw [zeroLocus_span]
    ext P
    simp [entry_universalPoint, coordinate, Set.subset_def]
  exact ⟨_, isoAlgSpec (corepresentableByCoordinateRing w k),
    (congrArg (fun s : Set (PrimeSpectrum (CoordinateRing w k)) ↦ topologicalKrullDim s)
      ((setOf_notMem_isoAlgSpec _ hI).trans h₂)).trans h⟩

/-- The closed substack where the entries of the crossings in `S` vanish has a generic point. -/
theorem exists_genericPoint {S : Finset (Fin w.length)} {U : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra k L) (z : (braidStack w k).Points L), z ∉ U.1 L ∧
      ∀ (V : OpenPart (braidStack w k)) (A : Type) [Field A] [Algebra k A]
        (x : (braidStack w k).Points A), x ∈ V.1 A → x ∉ U.1 A → z ∈ V.1 L := by
  classical
  have hU' {A : Type} [Field A] [Algebra k A] {f : CoordinateRing w k →ₐ[k] A} :
      mapPoint f (universalPoint w k) ∉ U.1 A ↔ ∀ a ∈ S, f (coordinate k (entryPlace a)) = 0 := by
    have h (I : Ideal A) : I ≠ ⊤ ↔ I = ⊥ :=
      ⟨(Ideal.eq_bot_or_top I).resolve_right, fun h ↦ h ▸ bot_ne_top⟩
    rw [hU, ← Ne, h, Ideal.span_eq_bot, Set.forall_mem_image]
    simp_rw [entry_mapPoint, entry_universalPoint]
    rfl
  let R := MvPolynomial (Place w) k
  let φ : R →ₐ[k] R := MvPolynomial.aeval fun i ↦ if i ∈ entryPlace '' (S : Set _) then 0 else .X i
  have hφ {A : Type} [CommRing A] [Algebra k A] {f : R →ₐ[k] A}
      (hf : ∀ a ∈ S, f (.X (entryPlace a)) = 0) : f.comp φ = f := MvPolynomial.algHom_ext fun i ↦ by
    simp only [AlgHom.comp_apply, φ, MvPolynomial.aeval_X]
    split_ifs with hi
    · obtain ⟨a, ha, rfl⟩ := hi
      rw [map_zero, hf a ha]
    · rfl
  let L := FractionRing R
  let g₀ : R →ₐ[k] L := (IsScalarTower.toAlgHom k R L).comp φ
  have hg₀ : g₀ (determinant w k) ≠ 0 := by
    obtain ⟨v, hv, hdet⟩ := exists_eval (k := k) S
    refine (map_ne_zero_iff _ (IsFractionRing.injective R L)).2 fun h ↦ hdet ?_
    have h₁ := hφ (f := MvPolynomial.aeval v) fun a ha ↦ by
      rw [MvPolynomial.aeval_X, (hv a).2 ha]
    have h₂ := congr($h₁ (determinant w k))
    rw [AlgHom.comp_apply, show φ (determinant w k) = 0 from h, map_zero] at h₂
    exact h₂.symm
  let g : CoordinateRing w k →ₐ[k] L := IsLocalization.liftAlgHom
    (M := Submonoid.powers (determinant w k)) (f := g₀) fun ⟨_, m, hm⟩ ↦
      isUnit_iff_ne_zero.2 (hm ▸ by simpa using pow_ne_zero m hg₀)
  have hg (p : R) : g (algebraMap R _ p) = g₀ p := IsLocalization.lift_eq _ p
  refine ⟨L, inferInstance, inferInstance, mapPoint g (universalPoint w k), hU'.2 fun a ha ↦ ?_,
    fun V A _ _ x hx hx' ↦ ?_⟩
  · refine (hg _).trans ((congrArg (algebraMap R L) ?_).trans (map_zero _))
    exact (MvPolynomial.aeval_X _ _).trans (if_pos ⟨a, ha, rfl⟩)
  obtain ⟨f, rfl, -⟩ := existsUnique_mapPoint x
  obtain ⟨I, hI⟩ := V.2 _ (universalPoint w k)
  obtain ⟨i, hi, hfi⟩ := SetLike.not_le_iff_exists.1
    ((map_eq_top_iff_not_le_ker f.toRingHom I).1 ((hI A f).1 hx))
  refine (hI L g).2 ((map_eq_top_iff_not_le_ker g.toRingHom I).2 fun h ↦ hfi ?_)
  obtain ⟨⟨p, s⟩, hps⟩ := IsLocalization.surj (Submonoid.powers (determinant w k)) i
  have hp : φ p = 0 := IsFractionRing.injective R L (by
    rw [map_zero]
    exact (hg p).symm.trans (by rw [← hps, map_mul, show g i = 0 from h hi, zero_mul]))
  have hfp : f (algebraMap R _ p) = 0 := by
    have := congr($(hφ (f := f.comp (IsScalarTower.toAlgHom k R _)) (hU'.1 hx')) p)
    rw [AlgHom.comp_apply, hp, map_zero] at this
    exact this.symm
  rw [← hps, map_mul] at hfp
  exact ((IsLocalization.map_units (CoordinateRing w k) s).map f).mul_left_eq_zero.1 hfp

/-- This closed substack is irreducible. -/
theorem le_or_le_of_inf_le {S : Finset (Fin w.length)} {U V W : OpenPart (braidStack w k)}
    (hU : ∀ (A : Type) [CommRing A] [Algebra k A] (x : (braidStack w k).Points A),
      x ∈ U.1 A ↔ Ideal.span ((entry · x) '' (S : Set (Fin w.length))) = ⊤)
    (h : V.1 ⊓ W.1 ≤ U.1) : V.1 ≤ U.1 ∨ W.1 ≤ U.1 := by
  obtain ⟨L, _, _, z, hz, hz'⟩ := exists_genericPoint hU
  by_contra! h'
  have key {V : OpenPart (braidStack w k)} (hV : ¬ V.1 ≤ U.1) : z ∈ V.1 L := by
    by_contra hzV
    exact hV fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun B _ _ f ↦
      by_contra fun hf ↦ hzV (hz' V B _ (OpenPart.map f hx) hf)
  exact hz (h _ _ _ ⟨key h'.1, key h'.2⟩)

end FurtherNotions.WebsterWilliamson
