import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.FreeValues
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.OpenCover
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Coloured.Supports.Space
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.WebAtlas
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Coordinates
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.Jacobian
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Smooth.StratumSupport

/-!
# Coordinates on the space of a web

The complement of an open substack of the quotient stack of a web is smooth at a general point: near
the point it is the zero set of some functions with free values.

## Main definitions

* `WebsterWilliamson.Web.polynomialFunction W k p`: a polynomial in the entries of the matrices, as
  a function on the space.

## Main results

* `WebsterWilliamson.Web.exists_haveFreeValues`: the functions.
-/

open Matrix MvPolynomial

noncomputable section

namespace WebsterWilliamson.Web

open QuotientStack blockSubgroup

variable {N : ℕ} (W : Web N) {k : Type}

/-- The entries of the matrices of a point of the space of a web. -/
def entries [CommRing k] {A : Type} [CommRing A] [Algebra k A] (x : (W.stack k).Points A)
    (i : Place W.vertex) : A :=
  (W.points A x i.1.1).1.1 i.1.2.1 i.1.2.2

variable (k) in
/-- A polynomial in the entries of the matrices, as a function on the space of a web. -/
def polynomialFunction [CommRing k] (p : MvPolynomial (Place W.vertex) k) :
    SemiInvariant (W.stack k).spaceStack :=
  .ofSubsingleton (fun _ _ _ x ↦ aeval (W.entries (k := k) x) p) fun _ _ _ _ _ _ f x ↦
    comp_aeval_apply (W.entries (k := k) x) f p

theorem entries_injective [CommRing k] {A : Type} [CommRing A] [Algebra k A] :
    Function.Injective (W.entries (k := k) (A := A)) := fun x y h ↦ (W.points A).injective <| by
  refine funext fun a ↦ Subtype.ext (Units.ext ?_)
  rw [← ofEntries_apply (W.points A x) a, ← ofEntries_apply (W.points A y) a]
  exact congrArg (ofEntries · a) h

variable [Fintype W.Vertex] [Field k]

/-- The points of the space of a web with values in `A` are the families of entries such that the
determinants are invertible. -/
theorem exists_entries_eq {A : Type} [CommRing A] [Algebra k A] {v : Place W.vertex → A}
    (hv : IsUnit (aeval v (determinant W.vertex k))) :
    ∃ x : (W.stack k).Points A, W.entries x = v := by
  have h := (isUnit_map_determinant (aeval v : MvPolynomial _ k →ₐ[k] A).toRingHom).1 hv
  have h' : (fun i ↦ (aeval v : MvPolynomial _ k →ₐ[k] A).toRingHom (X i)) = v :=
    funext (aeval_X v)
  simp only [h'] at h
  exact ⟨(W.points A).symm fun a ↦ ⟨GeneralLinearGroup.mk'' _ (h a), ofEntries_eq_zero v a⟩,
    funext fun i ↦ dif_pos i.2⟩

theorem isUnit_determinant {A : Type} [CommRing A] [Algebra k A] (x : (W.stack k).Points A) :
    IsUnit (aeval (W.entries x) (determinant W.vertex k)) := by
  refine (isUnit_map_determinant (aeval (W.entries x)).toRingHom).2 fun a ↦ ?_
  have h : (fun i ↦ (aeval (W.entries x) : MvPolynomial _ k →ₐ[k] A).toRingHom (X i)) =
      W.entries x := funext (aeval_X _)
  rw [h, show ofEntries (W.entries x) a = (W.points A x a).1.1 from ofEntries_apply _ a]
  exact (isUnit_iff_isUnit_det _).1 (W.points A x a).1.isUnit

/-- Polynomials have free values where a minor of their Jacobian matrix is invertible. -/
theorem haveFreeValues_polynomialFunction {r : ℕ} {c : Fin r → MvPolynomial (Place W.vertex) k}
    {e : Fin r → Place W.vertex} {f : MvPolynomial (Place W.vertex) k}
    (hf : (Matrix.of fun i j ↦ pderiv (e j) (c i)).det ∣ f) :
    HaveFreeValues (W.polynomialFunction k f).openPart ∅ fun i ↦ W.polynomialFunction k (c i) := by
  classical
  intro A _ _ I hI x hx _ v hv
  have hI' : IsNilpotent I := ⟨2, hI⟩
  choose u hu using fun s ↦ Ideal.Quotient.mk_surjective (W.entries (k := k) x s)
  have hmk (p : MvPolynomial (Place W.vertex) k) :
      Ideal.Quotient.mk I (aeval u p) = aeval (W.entries (k := k) x) p := by
    rw [← funext hu]
    exact comp_aeval_apply (R := k) u (Ideal.Quotient.mkₐ k I) p
  let M : Matrix (Fin r) (Fin r) A := .of fun i j ↦ aeval u (pderiv (e j) (c i))
  have hM : IsUnit M.det := by
    have h : M.det = aeval u (Matrix.of fun i j ↦ pderiv (e j) (c i)).det := by
      rw [AlgHom.map_det]
      rfl
    rw [← hI'.isUnit_quotient_mk_iff, h, hmk]
    exact isUnit_of_dvd_unit (map_dvd _ hf) hx
  let d := M⁻¹ *ᵥ fun j ↦ v j - aeval u (c j)
  have hd (j) : d j ∈ I := by
    change ∑ l, M⁻¹ j l * (v l - aeval u (c l)) ∈ I
    refine I.sum_mem fun l _ ↦ I.mul_mem_left _ (Ideal.Quotient.eq.1 ?_)
    rw [hv, hmk]
    rfl
  let u' : Place W.vertex → A := u + ∑ j, Pi.single (e j) (d j)
  have hu' (s) : Ideal.Quotient.mk I (u' s) = W.entries (k := k) x s := by
    rw [← hu, Ideal.Quotient.eq, show u' s - u s = (∑ j, Pi.single (e j) (d j) : _ → A) s from
      add_sub_cancel_left _ _, Finset.sum_apply]
    refine I.sum_mem fun j _ ↦ ?_
    rw [Pi.single_apply]
    split_ifs
    exacts [hd j, I.zero_mem]
  obtain ⟨y, hy⟩ := W.exists_entries_eq (k := k) (v := u') (by
    rw [← hI'.isUnit_quotient_mk_iff]
    refine Eq.subst (motive := IsUnit) ?_ (W.isUnit_determinant (k := k) x)
    rw [← funext hu']
    exact (comp_aeval_apply (R := k) u' (Ideal.Quotient.mkₐ k I) _).symm)
  refine ⟨y, W.entries_injective (k := k) (funext fun s ↦ ?_), fun _ h ↦ h.elim, fun i ↦ ?_⟩
  · exact (congrArg (Ideal.Quotient.mk I) (congrFun hy s)).trans (hu' s)
  · have h : M *ᵥ d = fun j ↦ v j - aeval u (c j) := by
      rw [mulVec_mulVec, mul_nonsing_inv _ hM, one_mulVec]
    refine (congrArg (aeval · (c i)) hy).trans ((aeval_add_sum_single hI u e hd (c i)).trans ?_)
    exact (congrArg (_ + ·) (congrFun h i)).trans (add_sub_cancel _ _)

/-- A map that takes the universal point to a point evaluates polynomials at the entries. -/
theorem apply_algebraMap {A : Type} [CommRing A] [Algebra k A]
    (g : CoordinateRing W.vertex k →ₐ[k] A) (p : MvPolynomial (Place W.vertex) k) :
    g (algebraMap _ _ p) = aeval (W.entries (mapPoint g (W.universalPoint k))) p := by
  refine DFunLike.congr_fun (F := MvPolynomial (Place W.vertex) k →ₐ[k] A)
    (f := g.comp (IsScalarTower.toAlgHom k _ _)) (algHom_ext fun i ↦ ?_) p
  have h : W.entries (W.universalPoint k) i = coordinate k i := dif_pos i.2
  rw [aeval_X]
  exact congrArg g h.symm

/-- The ideal of the polynomials that vanish outside an open substack. -/
def complementIdeal (U : OpenPart (W.stack k)) : Ideal (MvPolynomial (Place W.vertex) k) where
  carrier := {p | ∀ (L : Type) [Field L] [Algebra k L] (x : (W.stack k).Points L), x ∉ U.1 L →
    aeval (W.entries x) p = 0}
  add_mem' hp hq L _ _ x hx := by rw [map_add, hp L x hx, hq L x hx, add_zero]
  zero_mem' _ _ _ _ _ := map_zero _
  smul_mem' p q hq L _ _ x hx := by rw [smul_eq_mul, map_mul, hq L x hx, mul_zero]

variable {W} {U V : OpenPart (W.stack k)}

omit [Fintype W.Vertex] in
theorem isRadical_complementIdeal : (W.complementIdeal U).IsRadical :=
  fun p ⟨n, hp⟩ L _ _ x hx ↦ eq_zero_of_pow_eq_zero ((map_pow _ p n).symm.trans (hp L x hx))

/-- A point lies in the open substack when the ideal of the complement becomes the unit ideal. -/
theorem mem_iff_map_complementIdeal_eq_top {A : Type} [CommRing A] [Algebra k A]
    (x : (W.stack k).Points A) :
    x ∈ U.1 A ↔ (W.complementIdeal U).map (aeval (W.entries x)) = ⊤ := by
  refine ⟨fun hx ↦ ?_, fun h ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦ ?_⟩
  · by_contra h
    obtain ⟨M, hM, hIM⟩ := Ideal.exists_le_maximal _ h
    let := Ideal.Quotient.field M
    let f := Ideal.Quotient.mkₐ k M
    obtain ⟨J, hJ⟩ := U.2 _ (W.universalPoint k)
    obtain ⟨g, hg, -⟩ := W.existsUnique_mapPoint (mapPoint f x)
    refine bot_ne_top (α := Ideal (A ⧸ M)) (Eq.trans (Eq.symm ?_)
      ((hJ _ g).1 (hg ▸ OpenPart.map f hx)))
    refine (Ideal.map_eq_bot_iff_le_ker _).2 fun a ha ↦ ?_
    obtain ⟨⟨p, _, n, rfl⟩, hp⟩ :=
      IsLocalization.surj (Submonoid.powers (determinant W.vertex k)) a
    have hp' : p ∈ W.complementIdeal U := fun L _ _ y hy ↦ by
      obtain ⟨g', hg', -⟩ := W.existsUnique_mapPoint y
      have h₁ : g' a = 0 := (Ideal.map_eq_bot_iff_le_ker _).1
        ((Ideal.eq_bot_or_top _).resolve_right fun h ↦ hy (hg' ▸ (hJ _ g').2 h)) ha
      rw [← hg', ← W.apply_algebraMap, ← hp, map_mul, h₁, zero_mul]
    have h₁ : g (algebraMap _ _ p) = 0 := by
      rw [W.apply_algebraMap, hg]
      refine (comp_aeval_apply (W.entries x) f p).symm.trans ?_
      exact Ideal.Quotient.eq_zero_iff_mem.2 (hIM (Ideal.mem_map_of_mem _ hp'))
    rw [← hp, map_mul] at h₁
    exact ((IsLocalization.map_units (CoordinateRing W.vertex k)
      (⟨_, n, rfl⟩ : Submonoid.powers (determinant W.vertex k))).map g).mul_left_eq_zero.1 h₁
  · by_contra hx
    refine bot_ne_top (α := Ideal L) (Eq.trans (Eq.symm ?_) ((congrArg (Ideal.map f) h).trans
      (Ideal.map_top f)))
    rw [Ideal.map_mapₐ]
    refine (Ideal.map_eq_bot_iff_le_ker _).2 fun p hp ↦ ?_
    have h₁ : f (aeval (W.entries x) p) = aeval (W.entries (mapPoint f x)) p :=
      comp_aeval_apply (W.entries x) f p
    exact h₁.trans (hp L _ hx)

/-- **Smooth points of the complement.** The complement of an open substack is the zero set of some
functions with free values, where another function is invertible. The latter does not vanish on the
complement, and the part where it is invertible can be chosen in every open substack that meets the
complement. -/
theorem exists_haveFreeValues [PerfectField k] (h : ¬ V.1 ≤ U.1) :
    ∃ (f : MvPolynomial (Place W.vertex) k) (r : ℕ) (c : Fin r → MvPolynomial (Place W.vertex) k),
      HaveFreeValues (W.polynomialFunction k f).openPart ∅
        (fun i ↦ W.polynomialFunction k (c i)) ∧
      (∃ (L : Type) (_ : Field L) (_ : Algebra k L) (x : (W.stack k).Points L), x ∉ U.1 L ∧
        aeval (W.entries x) f ≠ 0) ∧
      ∀ (A : Type) [CommRing A] [Algebra k A] (x : (W.stack k).Points A),
        IsUnit (aeval (W.entries x) f) → x ∈ V.1 A ∧
          (x ∈ U.1 A ↔ Ideal.span (Set.range fun i ↦ aeval (W.entries x) (c i)) = ⊤) := by
  obtain ⟨L, _, _, x, hx, hxV⟩ : ∃ (L : Type) (_ : Field L) (_ : Algebra k L)
      (x : (W.stack k).Points L), x ∉ U.1 L ∧ x ∈ V.1 L := by
    by_contra! h'
    exact h fun A _ _ x hx ↦ OpenPart.mem_of_forall_field fun L _ _ f ↦
      by_contra fun hf ↦ h' L _ _ _ hf (OpenPart.map f hx)
  let I := W.complementIdeal U
  obtain ⟨b, hb, hbx⟩ : ∃ b ∈ W.complementIdeal V, aeval (W.entries x) b ≠ 0 := by
    by_contra! h'
    exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker _).2 h').symm.trans
      ((mem_iff_map_complementIdeal_eq_top x).1 hxV))
  have := RingHom.ker_isPrime (aeval (W.entries x) : MvPolynomial (Place W.vertex) k →ₐ[k] L)
  obtain ⟨P, hP, hPx⟩ := Ideal.exists_minimalPrimes_le (I := I)
    (J := RingHom.ker (aeval (W.entries x) : MvPolynomial (Place W.vertex) k →ₐ[k] L))
      fun p hp ↦ hp L x hx
  have := hP.isPrime
  obtain ⟨r, c, e, f, -, -, hf, -, hdet, hc, hI⟩ := exists_isWeightedHomogeneous_jacobian
    (M := PUnit) (wt := 0) (J := ∅) isRadical_complementIdeal (fun p hp m ↦ by
      have h : IsWeightedHomogeneous (0 : Place W.vertex → PUnit) p m := fun _ _ ↦ rfl
      rwa [h.weightedHomogeneousComponent_same]) hP (by simp)
  refine ⟨f * b, r, c, W.haveFreeValues_polynomialFunction (e := e) (hdet.mul_right b), ?_,
    fun A _ _ y hy ↦ ?_⟩
  · let K := FractionRing (MvPolynomial (Place W.vertex) k ⧸ P)
    let φ : MvPolynomial (Place W.vertex) k →ₐ[k] K :=
      (IsScalarTower.toAlgHom k (MvPolynomial (Place W.vertex) k ⧸ P) K).comp
        (Ideal.Quotient.mkₐ k P)
    have hφ (p) : φ p = 0 ↔ p ∈ P :=
      (map_eq_zero_iff _ (IsFractionRing.injective (MvPolynomial (Place W.vertex) k ⧸ P) K)).trans
        Ideal.Quotient.eq_zero_iff_mem
    have hφ' : aeval (fun i ↦ φ (X i)) = φ := algHom_ext fun i ↦ aeval_X _ i
    obtain ⟨y, hy⟩ := W.exists_entries_eq (k := k) (v := fun i ↦ φ (X i)) (by
      rw [hφ', isUnit_iff_ne_zero, Ne, hφ]
      exact fun h ↦ (W.isUnit_determinant x).ne_zero (hPx h))
    refine ⟨K, inferInstance, inferInstance, y, fun hyU ↦ ?_, ?_⟩
    · rw [mem_iff_map_complementIdeal_eq_top, hy, hφ'] at hyU
      exact bot_ne_top (((Ideal.map_eq_bot_iff_le_ker φ).2 fun p hp ↦
        (hφ p).2 (hP.1.2 hp)).symm.trans hyU)
    · rw [hy, hφ', Ne, hφ]
      exact fun h ↦ (hP.isPrime.mem_or_mem h).elim hf fun h ↦ hbx (hPx h)
  · rw [map_mul] at hy
    refine ⟨(mem_iff_map_complementIdeal_eq_top y).2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.mem_map_of_mem _ hb) (isUnit_of_mul_isUnit_right hy)), ?_⟩
    rw [mem_iff_map_complementIdeal_eq_top]
    refine .of_eq (congrArg (· = ⊤) (le_antisymm (Ideal.map_le_iff_le_comap.2 fun p hp ↦ ?_)
      (Ideal.span_le.2 ?_)))
    · have h₁ := Ideal.mem_map_of_mem (aeval (W.entries y)) (hI p hp)
      rw [Ideal.map_span, map_mul] at h₁
      refine Ideal.mem_comap.2 ((Ideal.unit_mul_mem_iff_mem _ (isUnit_of_mul_isUnit_left hy)).1
        (Ideal.span_mono ?_ h₁))
      rintro _ ⟨_, ⟨i, hi, rfl⟩ | ⟨i, rfl⟩, rfl⟩
      · simp at hi
      · exact ⟨i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact Ideal.mem_map_of_mem _ (hc i)

end WebsterWilliamson.Web
