/-
The root datum of a connected reductive group as a root datum of Mathlib.
-/
import Canon.Lemmas.FurtherNotions.MathlibLinks.GeneratedRootPairing
import Canon.Lemmas.RootSystem.Components
import Canon.Lemmas.RootSystem.Normalization
import Canon.Lemmas.RootSystem.WordPositivity
import Canon.QuantumGroup.ReductiveDatum

/-!
# Root data of reductive groups and Mathlib's root data

The library gives a connected reductive group by its simple roots and coroots,
`QuantumGroup.ReductiveDatum`; Mathlib's `RootDatum` consists of all roots and coroots in two
lattices in perfect pairing. The two notions agree:

* `ReductiveDatum.rootDatum`: a reductive datum as a root datum of Mathlib, with the base
  `ReductiveDatum.base` of its simple roots; it is finite, crystallographic and reduced.
* `ReductiveDatum.exists_equiv_rootDatum`: every finite reduced root datum of Mathlib with a base
  comes from a reductive datum, and from one only by `ReductiveDatum.eq_of_root_coroot`.
* `CartanDatum.IsFiniteType.exists_isNormalized`, `CartanDatum.IsNormalized.eq_of_cartan_eq`: a
  Cartan matrix of finite type has exactly one family of normalised symmetrizers, so that they are
  no further datum.
-/

open Module QuantumGroup QuantumGroup.CartanDatum QuantumGroup.ReductiveDatum

namespace FurtherNotions

open FurtherNotions

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- Finite type is a property of the Cartan matrix: it does not depend on the symmetrizers. -/
theorem IsFiniteType.of_cartan_eq (hC : C.IsFiniteType) {C' : CartanDatum I}
    (h : C'.cartan = C.cartan) : C'.IsFiniteType := by
  obtain ⟨a, d, h1, h2, h3, h4⟩ := C
  obtain ⟨a', d', h1', h2', h3', h4'⟩ := C'
  obtain rfl : a' = a := h
  exact (exists_isLongestWord_iff _).1 hC.exists_isLongestWord

/-- A Cartan matrix of finite type has normalised symmetrizers. -/
theorem IsFiniteType.exists_isNormalized (hC : C.IsFiniteType) :
    ∃ C' : CartanDatum I, C'.cartan = C.cartan ∧ C'.IsFiniteType ∧ C'.IsNormalized := by
  classical
  obtain ⟨r, N, e, he, h0⟩ := C.exists_sigma_isIndecomposable
  choose D m hD hs using fun j => exists_isMultiple_isSimple
    (hC.comap (fun i => e ⟨j, i⟩) (e.injective.comp sigma_mk_injective)) (he j)
  let C' : CartanDatum I :=
    { cartan := C.cartan
      d := fun i => (D (e.symm i).1).d (e.symm i).2
      cartan_diag := C.cartan_diag
      cartan_nonpos := C.cartan_nonpos
      d_pos := fun i => (D _).d_pos _
      symm := fun i j => by
        obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective i
        obtain ⟨⟨y, j⟩, rfl⟩ := e.surjective j
        rw [e.symm_apply_apply, e.symm_apply_apply]
        rcases eq_or_ne x y with rfl | h
        · have := (D x).symm i j
          rwa [(hD x).cartan_eq] at this
        · rw [h0 _ _ _ _ h, h0 _ _ _ _ h.symm, mul_zero, mul_zero] }
  refine ⟨C', rfl, hC.of_cartan_eq rfl, fun S hS h => ?_⟩
  obtain ⟨s, hsS⟩ := hS
  obtain ⟨⟨x, i⟩, rfl⟩ := e.surjective s
  obtain ⟨j, hj⟩ := (hs x).2.2
  have hT : Finset.univ.filter (fun k => e ⟨x, k⟩ ∈ S) = Finset.univ :=
    (he x).2 _ ⟨i, by simpa using hsS⟩ fun k hk l hl => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hl
      exact le_antisymm (C.cartan_nonpos _ _ (ne_of_mem_of_not_mem hk hl))
        (not_lt.1 (h _ hk _ hl))
  refine ⟨e ⟨x, j⟩, (Finset.mem_filter.1 (hT.ge (Finset.mem_univ j))).2, ?_⟩
  change (D (e.symm (e ⟨x, j⟩)).1).d (e.symm (e ⟨x, j⟩)).2 = 1
  rw [e.symm_apply_apply]
  exact hj

/-- Normalised symmetrizers are the least ones: the indices at which another family is smaller form
a union of components, and the normalised family takes the value `1` on each of them. -/
theorem IsNormalized.d_le_of_cartan_eq (hn : C.IsNormalized) {C' : CartanDatum I}
    (h : C'.cartan = C.cartan) (i : I) : C.d i ≤ C'.d i := by
  classical
  by_contra! hlt
  obtain ⟨j, hj, hj1⟩ := hn (Finset.univ.filter fun j => C'.d j < C.d j)
    ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ i, hlt⟩⟩ fun a ha b hb hab => by
      have ha' := (Finset.mem_filter.1 ha).2
      have hb' := not_lt.1 fun hc => hb (Finset.mem_filter.2 ⟨Finset.mem_univ b, hc⟩)
      have h1 := C'.symm a b
      rw [h] at h1
      have h2 : C'.d a * C.d b = C.d a * C'.d b := by
        have h3 : ((C'.d a * C.d b : ℕ) : ℤ) = (C.d a * C'.d b : ℕ) := by
          refine mul_right_cancel₀ hab.ne ?_
          push_cast
          linear_combination (C.d b : ℤ) * h1 - (C'.d b : ℤ) * C.symm a b
        exact_mod_cast h3
      exact (Nat.mul_lt_mul_of_lt_of_le ha' hb' (C'.d_pos b)).ne' (by rw [h2])
  have := C'.d_pos j
  have := (Finset.mem_filter.1 hj).2
  omega

/-- Normalised symmetrizers are determined by the Cartan matrix. -/
theorem IsNormalized.eq_of_cartan_eq (hn : C.IsNormalized) {C' : CartanDatum I}
    (hn' : C'.IsNormalized) (h : C'.cartan = C.cartan) : C' = C := by
  have hd : C'.d = C.d := funext fun i =>
    le_antisymm (hn'.d_le_of_cartan_eq h.symm i) (hn.d_le_of_cartan_eq h i)
  cases C
  cases C'
  obtain rfl := h
  obtain rfl := hd
  rfl

end CartanDatum

namespace ReductiveDatum

variable {I Λ : Type*} [Fintype I] [DecidableEq I] [AddCommGroup Λ] [Free ℤ Λ]
  [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ)

variable {G} in
omit [DecidableEq I] in
/-- A reductive datum is determined by its simple roots and coroots. -/
theorem eq_of_root_coroot {G' : ReductiveDatum I Λ} (h : G'.root = G.root)
    (h' : G'.coroot = G.coroot) : G' = G := by
  have hc : G'.cartan = G.cartan := G.isNormalized.eq_of_cartan_eq G'.isNormalized <|
    Matrix.ext fun i j => by rw [← G'.coroot_root, ← G.coroot_root, h, h']
  cases G
  cases G'
  obtain rfl := hc
  obtain rfl := h
  obtain rfl := h'
  rfl

/-- The root datum of Mathlib with the simple roots and coroots of a reductive datum. -/
noncomputable def rootDatum : RootDatum G.cartan.roots Λ (Dual ℤ Λ) :=
  G.isFiniteType.rootPairingOf (Dual.eval ℤ Λ) (α := G.root)
    (γ := fun i => (G.coroot i).toIntLinearMap) G.coroot_root

/-- The simple roots are a base of the root datum. -/
noncomputable def base : G.rootDatum.Base :=
  G.isFiniteType.baseOf (Dual.eval ℤ Λ) G.coroot_root

/-- The root with the index `α_i` is the simple root. -/
@[simp]
theorem rootDatum_root_simpleIndex (i : I) :
    G.rootDatum.root (G.cartan.simpleIndex i) = G.root i :=
  G.isFiniteType.rootPairingOf_root_simpleIndex _ G.coroot_root i

/-- The coroot with the index `α_i` is the simple coroot. -/
@[simp]
theorem rootDatum_coroot_simpleIndex (i : I) :
    G.rootDatum.coroot (G.cartan.simpleIndex i) = (G.coroot i).toIntLinearMap :=
  G.isFiniteType.rootPairingOf_coroot_simpleIndex _ G.coroot_root i

/-- The root datum is reduced. -/
instance : G.rootDatum.IsReduced :=
  G.isFiniteType.isReduced_rootPairingOf _ G.coroot_root

end ReductiveDatum

/-- **Every root datum is that of a reductive datum.** A finite reduced root datum of Mathlib with a
base is, up to the numbering of its roots, the root datum of the reductive datum with the simple
roots and coroots of the base. -/
theorem ReductiveDatum.exists_equiv_rootDatum {ι Λ Λ' : Type*} [Finite ι] [DecidableEq ι]
    [AddCommGroup Λ] [Free ℤ Λ] [Module.Finite ℤ Λ] [AddCommGroup Λ'] {P : RootDatum ι Λ Λ'}
    [P.IsReduced] (b : P.Base) :
    ∃ (G : ReductiveDatum b.support Λ) (e : ι ≃ G.cartan.roots),
      (∀ i : b.support, G.root i = P.root i ∧ ∀ x, G.coroot i x = P.toLinearMap x (P.coroot i)) ∧
      ∀ i, P.root i = G.rootDatum.root (e i) ∧
        P.toLinearMap.flip (P.coroot i) = G.rootDatum.coroot (e i) := by
  obtain ⟨C, hC, h⟩ := CartanDatum.exists_cartan_eq_transpose_cartanMatrix b
  obtain ⟨C', hC', hfin, hn⟩ := hC.exists_isNormalized
  have h' := CartanDatum.apply_root_coroot_of_cartan_eq (hC'.trans h)
  let G : ReductiveDatum b.support Λ :=
    { cartan := C'
      isFiniteType := hfin
      isNormalized := hn
      root := fun i => P.root i
      coroot := fun i => (P.toLinearMap.flip (P.coroot i)).toAddMonoidHom
      coroot_root := h' }
  obtain ⟨e, he⟩ := CartanDatum.exists_equiv_rootPairingOf b hfin (hC'.trans h)
  refine ⟨G, e, fun i => ⟨rfl, fun x => rfl⟩, fun i => ⟨(he i).1, ?_⟩⟩
  rw [(he i).2, CartanDatum.IsFiniteType.rootPairingOf_coroot, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_zsmul _ _ _

end QuantumGroup

end FurtherNotions
