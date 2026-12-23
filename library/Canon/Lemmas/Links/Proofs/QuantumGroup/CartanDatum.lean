import Canon.Lemmas.SharedLemmasB.Proofs.CartanDatum
import Canon.Lemmas.RootSystem.TypeAFinite
import Canon.Lemmas.RootSystem.TypeAHighest
import Canon.RootSystem.SimplyLaced

/-!
# Cartan data of finite type, simply laced data and simple data

The library has two structures of Cartan data, `QuantumGroup.CartanDatum` and
`Canon.CartanDatum`. Both consist of a generalised Cartan matrix and of positive integers that
symmetrise it, so they are in bijection (`cartanDatumEquiv`). Here the data of finite type, the
simply laced data and the simple data of the two structures are compared.

## Main results

* `Published.Links.CartanDatum.isFiniteType_iff`: the data of finite type correspond. The one
  notion asks for a finite index set, the other is defined over a finite index set only.
* `Published.Links.CartanDatum.isSimplyLaced_iff`: the simply laced data correspond.
* `Published.Links.CartanDatum.isSimple_iff`: the simple data correspond when some symmetriser is
  `1`. The one notion asks for this, the other leaves the scale of the symmetrisers free.
* `Published.Links.CartanDatum.isSimple_cartanDatumEquiv_iff`: the simple data with a free scale
  are the positive multiples of those with a symmetriser `1`.
* `Published.Links.CartanDatum.exists_isSimple_and_not_isSimple`: the scale makes a difference.
-/

namespace Published.Links.CartanDatum

variable {I : Type*}

/-- The Cartan data `QuantumGroup.CartanDatum` and `Canon.CartanDatum` on an index set are in
bijection: both consist of a generalised Cartan matrix and of positive integers that symmetrise
it. -/
def cartanDatumEquiv : QuantumGroup.CartanDatum I ≃ Canon.CartanDatum I where
  toFun C := C.toOther
  invFun D := ⟨D.a, D.d, D.a_self, fun _ _ h => D.a_nonpos h, D.d_pos, D.symmetrizable⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The bijection `cartanDatumEquiv` keeps the Cartan matrix. -/
@[simp]
theorem cartanDatumEquiv_a (C : QuantumGroup.CartanDatum I) (i j : I) :
    (cartanDatumEquiv C).a i j = C.cartan i j := rfl

/-- The bijection `cartanDatumEquiv` keeps the symmetrisers. -/
@[simp]
theorem cartanDatumEquiv_d (C : QuantumGroup.CartanDatum I) (i : I) :
    (cartanDatumEquiv C).d i = C.d i := rfl

/-- The Cartan data of finite type `Canon.CartanDatum.IsFiniteType` are those with a finite index
set that are of finite type in the sense of `QuantumGroup.CartanDatum.IsFiniteType`. -/
theorem isFiniteType_iff (D : Canon.CartanDatum I) :
    D.IsFiniteType ↔ ∃ _ : Fintype I, (cartanDatumEquiv.symm D).IsFiniteType := by
  constructor
  · intro h
    have := h.1
    have := Fintype.ofFinite I
    exact ⟨this, SharedLemmasB.isFiniteType_of_toOther (C := cartanDatumEquiv.symm D) h⟩
  · rintro ⟨_, h⟩
    exact (cartanDatumEquiv.symm D).isFiniteType_toOther h

/-- The simply laced Cartan data `Canon.CartanDatum.IsSimplyLaced` are the simply laced Cartan
data `QuantumGroup.CartanDatum.IsSimplyLaced`. -/
theorem isSimplyLaced_iff (C : QuantumGroup.CartanDatum I) :
    (cartanDatumEquiv C).IsSimplyLaced ↔ C.IsSimplyLaced :=
  Iff.rfl

variable [Fintype I]

/-- Over a finite index set `Canon.CartanDatum.IsFiniteType` and
`QuantumGroup.CartanDatum.IsFiniteType` are the same condition. -/
theorem isFiniteType_cartanDatumEquiv_iff (C : QuantumGroup.CartanDatum I) :
    (cartanDatumEquiv C).IsFiniteType ↔ C.IsFiniteType :=
  ⟨SharedLemmasB.isFiniteType_of_toOther, C.isFiniteType_toOther⟩

/-- A Cartan datum is simple in the sense of `QuantumGroup.CartanDatum.IsSimple` exactly when it is
simple in the sense of `Canon.CartanDatum.IsSimple` and some symmetriser is `1`. -/
theorem isSimple_iff (C : QuantumGroup.CartanDatum I) :
    C.IsSimple ↔ (cartanDatumEquiv C).IsSimple ∧ ∃ i, C.d i = 1 :=
  SharedLemmasB.isSimple_iff_toOther C

/-- Among the symmetrisers of a datum that is simple in the sense of `Canon.CartanDatum.IsSimple`
there is one that divides all the others. -/
theorem exists_d_eq_symmetriserGcd {D : Canon.CartanDatum I} (h : D.IsSimple) :
    ∃ i, D.d i = D.symmetriserGcd := by
  by_contra! hne
  have hd := fun i => (h.d_eq_or_eq i).resolve_left (hne i)
  obtain ⟨i⟩ := h.2.1
  exact hne i (Nat.dvd_antisymm (Finset.dvd_gcd fun j _ => (hd i).trans (hd j).symm ▸ dvd_rfl)
    (D.symmetriserGcd_dvd i))

/-- A Cartan datum is simple in the sense of `Canon.CartanDatum.IsSimple` exactly when its
symmetrisers are a positive multiple of those of a datum with the same matrix that is simple in
the sense of `QuantumGroup.CartanDatum.IsSimple`. -/
theorem isSimple_cartanDatumEquiv_iff (C : QuantumGroup.CartanDatum I) :
    (cartanDatumEquiv C).IsSimple ↔ ∃ (m : ℕ) (C' : QuantumGroup.CartanDatum I),
      0 < m ∧ C'.IsSimple ∧ C.cartan = C'.cartan ∧ ∀ i, C.d i = m * C'.d i := by
  -- finite type and connectedness do not depend on the scale
  have key : ∀ (m : ℕ) (C' : QuantumGroup.CartanDatum I), 0 < m → C.cartan = C'.cartan →
      (∀ i, C.d i = m * C'.d i) →
      ((cartanDatumEquiv C).IsSimple ↔ (cartanDatumEquiv C').IsSimple) := by
    intro m C' hm ha hd
    have hs : C.simpleRoot = C'.simpleRoot := funext₂ fun i j => congrFun₂ ha j i
    have hn : ∀ β, C.rootNorm β = m * C'.rootNorm β := fun β => by
      simp only [QuantumGroup.CartanDatum.rootNorm, QuantumGroup.CartanDatum.form,
        QuantumGroup.CartanDatum.toWeight, hs, hd, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      push_cast
      ring
    have hf : C.IsFiniteType ↔ C'.IsFiniteType :=
      forall₂_congr fun β _ => by
        rw [hn, mul_pos_iff_of_pos_left (by exact_mod_cast hm)]
    simp only [Canon.CartanDatum.IsSimple, isFiniteType_cartanDatumEquiv_iff, hf,
      cartanDatumEquiv_a, ha]
  constructor
  · intro h
    have := h.2.1
    set g := (cartanDatumEquiv C).symmetriserGcd
    have hg : 0 < g := Canon.CartanDatum.symmetriserGcd_pos _
    have hdvd : ∀ i, g ∣ C.d i := Canon.CartanDatum.symmetriserGcd_dvd _
    let C' : QuantumGroup.CartanDatum I :=
      { C with
        d := fun i => C.d i / g
        d_pos := fun i => Nat.div_pos (Nat.le_of_dvd (C.d_pos i) (hdvd i)) hg
        symm := fun i j => by
          have h1 : ∀ i, ((C.d i / g : ℕ) : ℤ) * g = C.d i := fun i => by
            exact_mod_cast Nat.div_mul_cancel (hdvd i)
          refine mul_right_cancel₀ (by exact_mod_cast hg.ne' : (g : ℤ) ≠ 0) ?_
          rw [mul_right_comm, h1, mul_right_comm, h1, C.symm] }
    have hd : ∀ i, C.d i = g * C'.d i := fun i => (Nat.mul_div_cancel' (hdvd i)).symm
    obtain ⟨i, hi⟩ := exists_d_eq_symmetriserGcd h
    exact ⟨g, C', hg, (isSimple_iff C').2 ⟨(key g C' hg rfl hd).1 h, i,
      (congrArg (· / g) hi).trans (Nat.div_self hg)⟩, rfl, hd⟩
  · rintro ⟨m, C', hm, h, ha, hd⟩
    exact (key m C' hm ha hd).2 ((isSimple_iff C').1 h).1

/-- The two notions of a simple datum differ: the datum of type `A₁` with the symmetriser `2`
instead of `1` is simple in the sense of `Canon.CartanDatum.IsSimple`, but not in the sense of
`QuantumGroup.CartanDatum.IsSimple`. -/
theorem exists_isSimple_and_not_isSimple :
    ∃ C : QuantumGroup.CartanDatum (Fin 1), (cartanDatumEquiv C).IsSimple ∧ ¬ C.IsSimple := by
  let A := QuantumGroup.CartanDatum.typeA 1
  have hA : A.IsSimple := ⟨QuantumGroup.CartanDatum.isFiniteType_typeA 1,
    QuantumGroup.CartanDatum.isIndecomposable_of_cartan_eq_A rfl, 0, rfl⟩
  refine ⟨{ A with
    d := fun _ => 2
    d_pos := fun _ => two_pos
    symm := fun i j => by rw [Subsingleton.elim i j] }, ?_, fun h => ?_⟩
  · exact (isSimple_cartanDatumEquiv_iff _).2 ⟨2, A, two_pos, hA, rfl, fun _ => rfl⟩
  · obtain ⟨_, h⟩ := h.2.2
    exact OfNat.ofNat_ne_one 2 h

end Published.Links.CartanDatum
