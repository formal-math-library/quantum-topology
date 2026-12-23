import Canon.DerivedGeometry.DG.HomologyModule
import Canon.Lemmas.LanglandsTheory.UnitAssociative.ClassValues

/-!
# Maps of tuples that are tensor products on homology

A map of tuples is a tensor product on homology at a position when the values on classes generate
the homology of its target additively and every family of functionals on the homology of the
inputs has a product on the homology of the target.  Then no homology lies above the sum of
bounds on the inputs, a value of non-zero classes is non-zero, and the values in the top degree
generate it.

## Main definitions and results

* `LanglandsTheory.IsHomologyTensor`, with `homologyVanishes`, `classValue_ne_zero` and
  `closure_range_classValue`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Koszul CommDGAlgCat

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- A function of classes in all degrees takes one value on one cycle in equal degrees. -/
theorem apply_mk_congr {R : CommDGAlgCat.{u} k} {N : DGModule R.obj} {β : Sort*}
    (F : ∀ n, N.homology n → β) {m n : ℤ} (h : m = n) {x y : N.carrier} (hxy : x = y)
    (hx : x ∈ N.cycles m) (hy : y ∈ N.cycles n) :
    F m (QuotientAddGroup.mk ⟨x, hx⟩) = F n (QuotientAddGroup.mk ⟨y, hy⟩) := by
  subst h hxy
  rfl

variable {A B : ModuleTuple.{u} k} (G : A ⟶ B) (j : Fin B.index.card)

/-- A function of classes in all degrees takes one value at values of tuples of cycles that agree
at the inputs. -/
theorem apply_classValue_congr {β : Sort*} (F : ∀ n, (B.obj j).homology n → β)
    {e e' : Fin A.index.card → ℤ} (x : ∀ c, (A.obj c).cycles (e c))
    (x' : ∀ c, (A.obj c).cycles (e' c))
    (h : ∀ c ∈ fibre G.indexHom j, e c = e' c ∧ (x c).1 = (x' c).1) :
    F _ (classValue G j fun c => QuotientAddGroup.mk (x c)) =
      F _ (classValue G j fun c => QuotientAddGroup.mk (x' c)) := by
  rw [classValue_mk, classValue_mk]
  exact apply_mk_congr F (Finset.sum_congr rfl fun c hc => (h c hc).1)
    ((G.maps j).congr' fun c hc => DGModule.Homog.ext (h c hc).1 (h c hc).2) _ _

/-- A map of tuples is a **tensor product on homology** at a position: values of classes generate,
and functionals on the inputs multiply. -/
structure IsHomologyTensor : Prop where
  /-- Subgroups with all values on classes are everything. -/
  span : ∀ P : ∀ n, AddSubgroup ((B.obj j).homology n),
    (∀ (e : Fin A.index.card → ℤ) (ξ : ∀ c, (A.obj c).homology (e c)),
      classValue G j ξ ∈ P (∑ c ∈ fibre G.indexHom j, e c)) → ∀ n, P n = ⊤
  /-- Functionals on the inputs have a product. -/
  detect : ∀ φ : ∀ c (i : ℤ), (A.obj c).homology i →ₗ[A.alg.zeroHomology] A.alg.zeroHomology,
    ∃ Φ : ∀ n, (B.obj j).homology n →+ A.alg.zeroHomology,
      ∀ (e : Fin A.index.card → ℤ) (ξ : ∀ c, (A.obj c).homology (e c)),
        Φ _ (classValue G j ξ) = ∏ c ∈ fibre G.indexHom j, φ c (e c) (ξ c)

namespace IsHomologyTensor

variable {G j}

/-- A subgroup with all non-vanishing values is everything. -/
theorem eq_top (hG : IsHomologyTensor G j) (P : ∀ n, AddSubgroup ((B.obj j).homology n))
    (h : ∀ (e : Fin A.index.card → ℤ) (ξ : ∀ c, (A.obj c).homology (e c)),
      (∀ c ∈ fibre G.indexHom j, ξ c ≠ 0) →
        classValue G j ξ ∈ P (∑ c ∈ fibre G.indexHom j, e c)) (n : ℤ) : P n = ⊤ := by
  refine hG.span P (fun e ξ => ?_) n
  by_cases h0 : ∀ c ∈ fibre G.indexHom j, ξ c ≠ 0
  · exact h e ξ h0
  · push Not at h0
    obtain ⟨c, hc, hc0⟩ := h0
    exact (classValue_eq_zero G j hc hc0).symm ▸ zero_mem _

/-- **No homology above the sum of bounds on the inputs.** -/
theorem homologyVanishes (hG : IsHomologyTensor G j) (b : Fin A.index.card → ℤ)
    (hb : ∀ c ∈ fibre G.indexHom j, ∀ i, b c < i → (A.obj c).HomologyVanishes i) {n : ℤ}
    (hn : ∑ c ∈ fibre G.indexHom j, b c < n) : (B.obj j).HomologyVanishes n := by
  have h := hG.eq_top (fun m => if ∑ c ∈ fibre G.indexHom j, b c < m then ⊥ else ⊤)
    (fun e ξ hξ => ?_) n
  · simp only [if_pos hn] at h
    intro x hx
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : (B.obj j).cycles n)).1
      ((SetLike.ext_iff.1 h _).2 trivial : _ ∈ (⊥ : AddSubgroup ((B.obj j).homology n)))
  · split_ifs with hlt
    · obtain ⟨c, hc, hbc⟩ := Finset.exists_lt_of_sum_lt hlt
      refine absurd ?_ (hξ c hc)
      obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (ξ c)
      exact hx ▸ (QuotientAddGroup.eq_zero_iff _).2 (hb c hc _ hbc x.2)
    · trivial

/-- An input without homology gives a value without homology. -/
theorem homologyVanishes_of_acyclic (hG : IsHomologyTensor G j) {a : Fin A.index.card}
    (ha : a ∈ fibre G.indexHom j) (h : ∀ i, (A.obj a).HomologyVanishes i) (n : ℤ) :
    (B.obj j).HomologyVanishes n := by
  have h' := hG.eq_top (fun _ => ⊥) (fun e ξ hξ => absurd ?_ (hξ a ha)) n
  · intro x hx
    exact (QuotientAddGroup.eq_zero_iff (⟨x, hx⟩ : (B.obj j).cycles n)).1
      ((SetLike.ext_iff.1 h' _).2 trivial : _ ∈ (⊥ : AddSubgroup ((B.obj j).homology n)))
  · obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (ξ a)
    exact hx ▸ (QuotientAddGroup.eq_zero_iff _).2 (h _ x.2)

/-- **A value of non-zero classes is non-zero**, over a field. -/
theorem classValue_ne_zero (hG : IsHomologyTensor G j) (hF : IsField A.alg.zeroHomology)
    {e : Fin A.index.card → ℤ} {ξ : ∀ c, (A.obj c).homology (e c)}
    (h : ∀ c ∈ fibre G.indexHom j, ξ c ≠ 0) : classValue G j ξ ≠ 0 := by
  classical
  let _ : Field A.alg.zeroHomology := hF.toField
  have hφ : ∀ c (i : ℤ), ∃ φ : (A.obj c).homology i →ₗ[A.alg.zeroHomology] A.alg.zeroHomology,
      c ∈ fibre G.indexHom j → ∀ hi : i = e c, φ (hi ▸ ξ c) ≠ 0 := by
    intro c i
    by_cases hi : c ∈ fibre G.indexHom j ∧ i = e c
    · obtain ⟨hc, rfl⟩ := hi
      obtain ⟨φ, hφ⟩ := not_forall.1 fun h' =>
        h c hc ((Module.forall_dual_apply_eq_zero_iff A.alg.zeroHomology (ξ c)).1 h')
      exact ⟨φ, fun _ _ => hφ⟩
    · exact ⟨0, fun hc h' => absurd ⟨hc, h'⟩ hi⟩
  choose φ hφ using hφ
  obtain ⟨Φ, hΦ⟩ := hG.detect φ
  intro h0
  have h1 := hΦ e ξ
  rw [h0, map_zero] at h1
  obtain ⟨c, hc, hc0⟩ := Finset.prod_eq_zero_iff.1 h1.symm
  exact hφ c _ hc rfl hc0

/-- **The values in the top degree generate it.** -/
theorem closure_range_classValue (hG : IsHomologyTensor G j) (e : Fin A.index.card → ℤ)
    (hb : ∀ c ∈ fibre G.indexHom j, ∀ i, e c < i → (A.obj c).HomologyVanishes i) :
    AddSubgroup.closure
      (Set.range (classValue G j : (∀ c, (A.obj c).homology (e c)) → _)) = ⊤ := by
  classical
  set C := AddSubgroup.closure
    (Set.range (classValue G j : (∀ c, (A.obj c).homology (e c)) → _))
  let cast : ∀ {m} (_ : m = ∑ c ∈ fibre G.indexHom j, e c),
      (B.obj j).homology m →+ (B.obj j).homology (∑ c ∈ fibre G.indexHom j, e c) :=
    fun h => h ▸ AddMonoidHom.id _
  have h := hG.eq_top
    (fun m => if hm : m = _ then C.comap (cast hm) else ⊤) (fun e' ξ hξ => ?_)
    (∑ c ∈ fibre G.indexHom j, e c)
  · rwa [dif_pos rfl] at h
  · split_ifs with hm
    · have hle : ∀ c ∈ fibre G.indexHom j, e' c ≤ e c := fun c hc => not_lt.1 fun hlt => by
        obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective (ξ c)
        exact hξ c hc (hx ▸ (QuotientAddGroup.eq_zero_iff _).2 (hb c hc _ hlt x.2))
      have he := (Finset.sum_eq_sum_iff_of_le hle).1 hm
      obtain ⟨x', rfl⟩ : ∃ x : ∀ c, (A.obj c).cycles (e' c),
          (fun c => QuotientAddGroup.mk (x c)) = ξ :=
        ⟨fun c => (ξ c).out, funext fun c => QuotientAddGroup.out_eq' _⟩
      let x : ∀ c, (A.obj c).cycles (e c) := fun c =>
        if hc : e' c = e c then ⟨(x' c).1, hc ▸ (x' c).2⟩ else 0
      have key := apply_classValue_congr G j
        (fun m z => ∀ hm : m = ∑ c ∈ fibre G.indexHom j, e c, cast hm z ∈ C) x x'
        fun c hc => ⟨(he c hc).symm, congrArg Subtype.val (dif_pos (he c hc))⟩
      exact AddSubgroup.mem_comap.2
        (key.mp (fun _ => AddSubgroup.subset_closure ⟨_, rfl⟩) hm)
    · trivial

end IsHomologyTensor

end LanglandsTheory

end
