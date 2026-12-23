/-
The homology of the cables of an unknot of framing zero and of its colours.
-/
import Canon.Lemmas.FurtherNotions.TurnbackTraces
import Canon.Lemmas.FurtherNotions.UnknotColours

/-!
# The cables of an unknot of framing zero

The Khovanov homology of the cables of an unknot of framing zero has the graded ranks
`q^t (q + q⁻¹)^m`.  A functor of cables with these ranks has the graded rank of the quantum integer
`[m + 1]` at the symmetric power `Symᵐ`.  When the dots on all strands have no common kernel below
the top degree, as for an unlink, it is the graded polynomial representation
(Hogancamp–Rose–Wedrich, §3.5).

## Main definitions

* `FurtherNotions.KirbyColour.HasUnknotRanks Φ`: the ranks of the cables.

## Main results

* `FurtherNotions.KirbyColour.finrank_symColoured`: the ranks at symmetric powers.
* `FurtherNotions.KirbyColour.nonempty_iso_unknotFunctor`: the polynomial representation.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits FoamCat FoamCat.KirbyColour LaurentPolynomial

namespace FurtherNotions.KirbyColour

section Dot

open FoamCat.DottedTL

variable {k : Type} [CommRing k]

/-- A dot on a strand moves each monomial without the strand to the one with it. -/
theorem flat_dot : ∀ {a b n : ℕ} (h : a + DottedTLGen.dot.dom + b = n)
    (h' : a + DottedTLGen.dot.cod + b = n) (ha : a < n) (F : (pol k).obj (obj k n))
    {x : Fin n → Bool} (_ : x ⟨a, ha⟩ = false),
    flat n ((pol k).map (gen .dot a b h h') F) (Function.update x ⟨a, ha⟩ true) = flat n F x
  | 0, b, n, h, h', ha, F, x, hx => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [flat_succ, slice_dot_zero, flat_succ]
    change flat n (if Function.update x 0 true 0 then slice F false else 0)
      (Fin.tail (Function.update x 0 true)) = _
    rw [Fin.tail_update_zero, Function.update_self, if_pos rfl]
    exact congrArg (fun s => flat n (slice F s) (Fin.tail x)) hx.symm
  | a + 1, b, n, h, h', ha, F, x, hx => by
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have ha' : a < n := by omega
    rw [flat_succ, slice_gen_succ .dot a b (by simp only [DottedTLGen.dom] at h ⊢; omega)
      (by simp only [DottedTLGen.cod] at h' ⊢; omega), flat_succ]
    change flat n _ (Fin.tail (Function.update x (Fin.succ ⟨a, ha'⟩) true)) = _
    rw [Fin.tail_update_succ, Function.update_of_ne (by simp)]
    exact flat_dot _ _ ha' _ hx

end Dot

variable {k : Type} [Field k]

/-- **The functor of one variable** in a bidegree. -/
def oneVariable (Φ : MultilinearFunctor k 1) (p : ℤ × ℤ) :
    ShiftedDottedTL k ⥤ ModuleCat.{0} k :=
  (Functor.pi' fun _ => 𝟭 _) ⋙ Φ.toFunctor ⋙ GradedObject.eval p

/-- The graded polynomial representation has the ranks of an unlink and no vectors that all dots
kill below the top degree. -/
theorem isUnlinkLike_unknotFunctor (d : ℤ) :
    DotFunctor.IsUnlinkLike (oneVariable (unknotFunctor (k := k)) (0, d)) d where
  finite t m := Module.Finite.equiv (nonempty_unknotPart_equiv t m d).some.symm
  finrank_eq t m := (nonempty_unknotPart_equiv t m d).some.finrank_eq.trans
    (Module.finrank_fintype_fun_eq_card k)
  eq_zero t m v hd hv := by
    refine Subtype.ext
      ((DottedTL.flat_bijective m).1 ((funext fun x => ?_).trans (map_zero _).symm))
    by_contra hne
    obtain ⟨a, ha⟩ : ∃ a, x a = false := by
      by_contra h
      have hx : x = fun _ => true := funext fun a => by simpa using not_exists.1 h a
      have hv' : v.1 ∈ polPart (ShiftedDottedTL.obj k t m) d := by
        have : v.1 ∈ unknotPart (ShiftedDottedTL.obj k t m) (0, d) := v.2
        rwa [unknotPart, if_pos rfl] at this
      have := mem_polPart_obj.1 hv' x hne
      simp only [monomialDegree, hx, Kirby.Pol.weight, if_true, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, mul_one] at this
      omega
    have := congrArg Subtype.val (hv a)
    rw [DotFunctor.dotOn_eq (b := m - 1 - a) (by omega)] at this
    refine hne ((flat_dot (b := m - 1 - a) (by simp only [DottedTLGen.dom]; omega)
      (by simp only [DottedTLGen.cod]; omega) a.2 v.1 ha).symm.trans ?_)
    exact (congrFun (congrArg (DottedTL.flat m) this) _).trans (congrFun (map_zero _) _)

variable (Φ Φ' : MultilinearFunctor k 1)

/-- The functor of the inserted variable in a bidegree, which is linear by definition. -/
def inserted (p : ℤ × ℤ) : ShiftedDottedTL k ⥤ ModuleCat.{0} k :=
  (Prod.sectR (fun _ : {j : Fin 1 // j ≠ 0} => ShiftedDottedTL.obj k 0 0) _ ⋙ colourInsert 0 ⋙
    Φ.toFunctor) ⋙ GradedObject.eval p

/-- A tuple of one with an inserted variable is this variable. -/
def insertIso : Prod.sectR (fun _ : {j : Fin 1 // j ≠ 0} => ShiftedDottedTL.obj k 0 0) _ ⋙
    colourInsert 0 ≅ Functor.pi' fun _ => 𝟭 (ShiftedDottedTL k) :=
  NatIso.pi' fun i => eqToIso (by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact congrArg (Prod.sectR (fun _ : {j : Fin 1 // j ≠ 0} => ShiftedDottedTL.obj k 0 0) _ ⋙ ·)
      (dif_pos rfl : (if h : (0 : Fin 1) = 0 then CategoryTheory.Prod.snd _ _
        else CategoryTheory.Prod.fst _ _ ⋙ Pi.eval (fun _ => ShiftedDottedTL k) ⟨0, h⟩) = _))

/-- The functor of the inserted variable is that of one variable. -/
def insertedIso (p : ℤ × ℤ) : inserted Φ p ≅ oneVariable Φ p :=
  Functor.isoWhiskerRight insertIso (Φ.toFunctor ⋙ GradedObject.eval p)

instance additive_inserted (p : ℤ × ℤ) : (inserted Φ p).Additive :=
  ⟨fun {A B f g} => by
    have := Φ.map_smul_add 0 (fun _ => ShiftedDottedTL.obj k 0 0) (1 : k) f g p
    rwa [one_smul, one_smul] at this⟩

instance linear_inserted (p : ℤ × ℤ) : Functor.Linear k (inserted Φ p) :=
  ⟨fun {A B} f c => by
    have h : (inserted Φ p).map (c • f + 0) = c • (inserted Φ p).map f + (inserted Φ p).map 0 :=
      Φ.map_smul_add 0 (fun _ => ShiftedDottedTL.obj k 0 0) c f 0 p
    rwa [Functor.map_zero, add_zero, add_zero] at h⟩

instance additive_oneVariable (p : ℤ × ℤ) : (oneVariable Φ p).Additive :=
  Functor.additive_of_iso (insertedIso Φ p)

instance linear_oneVariable (p : ℤ × ℤ) : Functor.Linear k (oneVariable Φ p) :=
  Functor.linear_of_iso k (insertedIso Φ p)

variable {Φ Φ'}

/-- Functors of tuples of one with isomorphic functors of one variable are isomorphic. -/
theorem nonempty_iso_of_oneVariable (h : ∀ p, Nonempty (oneVariable Φ p ≅ oneVariable Φ' p)) :
    Nonempty (Φ.toFunctor ≅ Φ'.toFunctor) := by
  let α : (Functor.pi' fun _ => 𝟭 _) ⋙ Φ.toFunctor ≅ (Functor.pi' fun _ => 𝟭 _) ⋙ Φ'.toFunctor :=
    NatIso.pi' fun p => (h p).some
  let β : Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0 ⋙
      (Functor.pi' fun _ : Fin 1 => 𝟭 (ShiftedDottedTL k)) ≅ 𝟭 _ :=
    NatIso.pi' fun i => eqToIso (by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      rfl)
  exact ⟨Functor.isoWhiskerRight β.symm Φ.toFunctor ≪≫
    Functor.isoWhiskerLeft (Pi.eval (fun _ : Fin 1 => ShiftedDottedTL k) 0) α ≪≫
      Functor.isoWhiskerRight β Φ'.toFunctor⟩

/-- A dot on a strand of a tuple of one. -/
theorem map_dotAt_eq_zero {t : ℤ} {m : ℕ} {p : ℤ × ℤ} (a : Parallel fun _ : Fin 1 => m)
    (v : Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p)
    (h : DotFunctor.dotOn (oneVariable Φ p) t m a.2 v = 0) :
    (Φ.toFunctor.map (dotAt (fun _ => t) (fun _ => m) a) p).hom v = 0 := by
  obtain ⟨i, a, ha⟩ := a
  obtain rfl : i = 0 := Subsingleton.elim _ _
  change a < m at ha
  have h₁ : a + DottedTLGen.dot.dom + (m - 1 - a) = m := by simp only [DottedTLGen.dom]; omega
  have h₂ : a + DottedTLGen.dot.cod + (m - 1 - a) = m := by simp only [DottedTLGen.cod]; omega
  have e : (fun _ : Fin 1 => ShiftedDottedTL.obj k (t - 2) m) =
      powers k ((fun _ => t) - Pi.single 0 2) fun _ => m := funext fun l => by
    obtain rfl : l = 0 := Subsingleton.elim _ _
    simp [powers]
  let f : powers k (fun _ : Fin 1 => t) (fun _ => m) ⟶
      fun _ => ShiftedDottedTL.obj k (t - 2) m :=
    fun _ => ShiftedDottedTL.gen .dot a (m - 1 - a) h₁ h₂ (DotFunctor.degree_dot t)
  have hd : dotAt (k := k) (fun _ => t) (fun _ => m) ⟨0, a, ha⟩ = f ≫ eqToHom e := by
    funext l
    obtain rfl : l = 0 := Subsingleton.elim _ _
    refine (dif_pos rfl).trans ?_
    rw [Pi.comp_apply, Functor.eqToHom_proj]
    exact ((ShiftedDottedTL.gen_eqToHom_comm .dot a (m - 1 - a) _ _ _ _ _ _ rfl _).trans
      (Category.id_comp _)).symm
  rw [hd, Φ.toFunctor.map_comp]
  rw [DotFunctor.dotOn_eq (b := m - 1 - a) h₁] at h
  exact (congrArg (Φ.toFunctor.map (eqToHom e) p).hom h).trans (map_zero _)

variable (Φ) in
/-- **The ranks of the cables of an unknot of framing zero**: `q^t (q + q⁻¹)^m` at `q^t cᵐ`, all in
homological degree `0`. -/
structure HasUnknotRanks : Prop where
  /-- The values are finite-dimensional. -/
  finite : ∀ t m p, Module.Finite k (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p)
  /-- The ranks. -/
  finrank_eq : ∀ (t : ℤ) (m : ℕ) (p : ℤ × ℤ),
    (Module.finrank k (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) p) : ℤ) =
      if p.1 = 0 then ((T t : LaurentPolynomial ℤ) * (T 1 + T (-1)) ^ m).coeff p.2 else 0

/-- The graded polynomial representation has these ranks. -/
theorem hasUnknotRanks_unknotFunctor : HasUnknotRanks (unknotFunctor (k := k)) where
  finite t m p := by
    change Module.Finite k (unknotPart (ShiftedDottedTL.obj k t m) p)
    obtain ⟨i, d⟩ := p
    by_cases hi : i = 0
    · subst hi
      exact Module.Finite.equiv (nonempty_unknotPart_equiv t m d).some.symm
    · rw [unknotPart, if_neg hi]
      infer_instance
  finrank_eq := finrank_unknotFunctor

variable (hΦ : HasUnknotRanks Φ)
include hΦ

/-- The values of a functor with these ranks are finite-dimensional in each bidegree. -/
theorem HasUnknotRanks.finite_oneVariable (p : ℤ × ℤ) (X : ShiftedDottedTL k) :
    Module.Finite k ((oneVariable Φ p).obj X) := by
  obtain ⟨t, m, rfl⟩ := exists_obj_eq X
  exact hΦ.finite t m p

/-- In each bidegree a functor with these ranks has the ranks of the polynomial representation. -/
theorem HasUnknotRanks.finrank_oneVariable (p : ℤ × ℤ) (t : ℤ) (m : ℕ) :
    Module.finrank k ((oneVariable Φ p).obj (ShiftedDottedTL.obj k t m)) =
      Module.finrank k ((oneVariable (unknotFunctor (k := k)) p).obj
        (ShiftedDottedTL.obj k t m)) :=
  Nat.cast_injective (R := ℤ)
    ((hΦ.finrank_eq t m p).trans (finrank_unknotFunctor (K := k) t m p).symm)

variable [CharZero k]

/-- The ranks of the symmetrised vectors are those of the polynomial representation. -/
theorem HasUnknotRanks.finrank_symmetrizedPart (p : ℤ × ℤ) (t : ℤ) (m : ℕ) :
    Module.finrank k (symmetrizedPart Φ p (fun _ => t) (fun _ => m)) =
      Module.finrank k (symmetrizedPart (unknotFunctor (k := k)) p (fun _ => t) (fun _ => m)) :=
  finrank_range_eq (hΦ.finite_oneVariable p) (hasUnknotRanks_unknotFunctor.finite_oneVariable p)
    (hΦ.finrank_oneVariable p) (isIdempotentElem_dottedSymmetrizer k t m)

variable {Ψ : (Fin 1 → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}
  (hΨ : IsColourExtension Φ.toFunctor Ψ)
include hΨ

/-- **An unknot of framing zero in a symmetric colour**: the homology coloured by `q^t Symᵐ` has the
graded rank `q^t (q^m + q^(m-2) + … + q^(-m))`, all in homological degree `0`. -/
theorem finrank_symColoured (p : ℤ × ℤ) (t : ℤ) (m : ℕ) :
    (Module.finrank k (Ψ.obj (fun _ => Ind.yoneda.obj (symPower k t m)) p) : ℤ) =
      if p.1 = 0 then
        (∑ r ∈ Finset.range (m + 1), T (2 * (r : ℤ) - m + t) : LaurentPolynomial ℤ).coeff p.2
      else 0 := by
  obtain ⟨e⟩ := nonempty_symColoured_equiv hΨ p (fun _ => t) fun _ => m
  rw [e.finrank_eq, invariants_cableAction, hΦ.finrank_symmetrizedPart p t m]
  exact finrank_symmetrizedPart_unknot p t m

omit hΨ in
/-- **Ranks and dots determine the homology of the cables of an unknot of framing zero**: when the
dots on all strands have no common kernel below the top degree, the functor is the graded polynomial
representation. -/
theorem nonempty_iso_unknotFunctor
    (hdot : ∀ (t : ℤ) (m : ℕ) (d : ℤ)
      (v : Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (0, d)), d < t + m →
      (∀ a, (Φ.toFunctor.map (dotAt (fun _ => t) (fun _ => m) a) (0, d)).hom v = 0) → v = 0) :
    Nonempty (Φ.toFunctor ≅ (unknotFunctor (k := k)).toFunctor) := by
  refine nonempty_iso_of_oneVariable fun p => ?_
  obtain ⟨i, d⟩ := p
  by_cases hi : i = 0
  · subst hi
    exact DotFunctor.IsUnlinkLike.nonempty_iso (d := d) ⟨fun t m => hΦ.finite t m _, fun t m =>
      (hΦ.finrank_oneVariable (0, d) t m).trans ((isUnlinkLike_unknotFunctor d).finrank_eq t m),
      fun t m v hv h => hdot t m d v hv fun a => map_dotAt_eq_zero a v (h a.2)⟩
      (isUnlinkLike_unknotFunctor d)
  · have hz : ∀ {Φ : MultilinearFunctor k 1}, HasUnknotRanks Φ → IsZero (oneVariable Φ (i, d)) :=
      fun {Φ} h => Functor.isZero _ fun X => by
        obtain ⟨t, m, rfl⟩ := exists_obj_eq X
        have := h.finite t m (i, d)
        have : Subsingleton (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (i, d)) :=
          Module.finrank_zero_iff.1
            (Nat.cast_injective (R := ℤ) ((h.finrank_eq t m (i, d)).trans (if_neg hi)))
        exact ModuleCat.isZero_of_subsingleton
          (Φ.toFunctor.obj (powers k (fun _ => t) fun _ => m) (i, d))
    exact ⟨(hz hΦ).iso (hz hasUnknotRanks_unknotFunctor)⟩

end FurtherNotions.KirbyColour

end
