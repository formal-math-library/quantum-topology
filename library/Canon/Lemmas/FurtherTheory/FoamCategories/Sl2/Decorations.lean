/-
The foams between shifted identity webs.
-/
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FiniteRank
import Canon.Lemmas.FurtherTheory.FoamCategories.Sl2.FreeWebs

/-!
# Decorations of identity webs

With the parameter free, the products of a power of the parameter and of dots on different uprights
labelled `1` are a basis of the foams from an identity web to itself, in each degree.

* `FurtherTheory.FreeFoam.Decorations`: those of one degree.
* `FurtherTheory.FreeFoam.existsUnique_sum_decoration`: they are a basis.
* `FurtherTheory.FreeFoam.nonempty_equiv_decorations`: the foams between two shifts of the web.
-/

open CategoryTheory PresentedBicategory FoamCat FoamCat.Sl2 Polynomial

noncomputable section

namespace FurtherTheory.FreeFoam

variable {m : ℕ} {ℓ : Labels m} {d : ℤ}

/-- The sets `S` of uprights labelled `1` and the numbers `n` with `2 |S| + 4 n = d`. -/
abbrev Decorations (ℓ : Labels m) (d : ℤ) : Type :=
  {p : Finset (Fin m) × ℕ // (∀ j ∈ p.1, ℓ j = 1) ∧ 2 * (p.1.card : ℤ) + 4 * p.2 = d}

/-- There are finitely many of them in each degree. -/
theorem finite_decorations : Finite (Decorations ℓ d) :=
  .of_injective (fun p => (p.1.1, (⟨p.1.2, by have := p.2.2; omega⟩ : Fin (d.toNat + 1))))
    fun p q h => by
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      exact Subtype.ext (Prod.ext h.1 h.2)

attribute [local instance] finite_decorations

/-- The dots on the uprights in `S` times the `n`-th power of the parameter. -/
def decoration (ℓ : Labels m) (p : Finset (Fin m) × ℕ) : Cell m :=
  foamCell (some ℓ) [] .param [] ^ p.2 * dotProd (some ℓ) (List.finRange m) p.1

/-- Decorations are foams of that degree. -/
theorem decoration_mem (p : Decorations ℓ d) : decoration ℓ p.1 ∈ cellsDeg (some ℓ) [] [] d := by
  refine ⟨mul_mem_cells ?_ (dotProd_mem_cells _), ?_⟩
  · have h := aeval_param_mem_cells (x := some ℓ) (X ^ p.1.2)
    rwa [aeval_X_pow] at h
  · exact mem_homogeneousPart_of_eq (param_pow_mul_dotProd_mem p.1.2 p.1.1) (by linarith [p.2.2])

/-- **The decorations are a basis** of the foams of one degree from an identity web to itself. -/
theorem existsUnique_sum_decoration {c : Cell m} (hc : c ∈ cellsDeg (some ℓ) [] [] d) :
    letI := Fintype.ofFinite (Decorations ℓ d)
    ∃! k : Decorations ℓ d → ℤ, c - ∑ p, k p • decoration ℓ p.1 ∈ foamIdeal (some ℓ) [] [] := by
  classical
  let := Fintype.ofFinite (Decorations ℓ d)
  have key : ∀ κ : Decorations ℓ d → ℤ, ∑ p, κ p • decoration ℓ p.1 ∈ foamIdeal (some ℓ) [] [] →
      κ = 0 := fun κ hκ => by
    let f : Finset (Fin m) → ℤ[X] := fun S =>
      ∑ p : Decorations ℓ d, if p.1.1 = S then monomial p.1.2 (κ p) else 0
    have hf : ∑ S, aeval (foamCell (some ℓ) [] .param []) (f S) *
        dotProd (some ℓ) (List.finRange m) S = ∑ p, κ p • decoration ℓ p.1 := by
      simp only [f, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_eq_single p.1.1 (fun S _ hS => by rw [if_neg hS.symm, map_zero, zero_mul])
        (by simp), if_pos rfl, aeval_monomial, decoration, ← smul_mul_assoc, eq_intCast,
        zsmul_eq_mul]
    obtain ⟨g, -, hg⟩ := existsUnique_sum_dotProd (ℓ := ℓ) (zero_mem (foamCells (some ℓ) [] []))
    have h₁ := hg f ⟨fun S hS => by
      obtain ⟨p, -, hp⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
      have e : p.1.1 = S := by
        by_contra h
        exact hp (if_neg h)
      exact e ▸ p.2.1, by rw [hf, zero_sub]; exact neg_mem hκ⟩
    have h₂ := hg 0 ⟨by simp, by simp⟩
    funext p
    have h := congrArg (fun q : ℤ[X] => q.coeff p.1.2) (congrFun (h₁.trans h₂.symm) p.1.1)
    simp only [f, finsetSum_coeff, Pi.zero_apply, coeff_zero] at h
    rw [Finset.sum_eq_single p (fun q _ hq => ?_) (by simp), if_pos rfl, coeff_monomial_same] at h
    · exact h
    · split_ifs with e
      · exact coeff_monomial_of_ne _ fun e' => hq (Subtype.ext (Prod.ext e e'.symm))
      · exact coeff_zero _
  obtain ⟨f, ⟨hf, hcf⟩, -⟩ := existsUnique_sum_dotProd hc.1
  have hex : c - ∑ p : Decorations ℓ d, (f p.1.1).coeff p.1.2 • decoration ℓ p.1 ∈
      foamIdeal (some ℓ) [] [] := by
    have h := proj_mem_ideal Gen.degree
      (fun x u v ρ h _ => relations_homogeneous x u v ρ h) hcf d
    rw [map_sub, proj_of_mem hc.2, if_pos rfl, map_sum] at h
    let N := Finset.univ.sup (fun S => (f S).natDegree) + d.toNat + 1
    have hN : ∀ S, (f S).natDegree < N := fun S => by
      have := Finset.le_sup (f := fun S => (f S).natDegree) (Finset.mem_univ S)
      omega
    have hp : ∀ S, PresentedBicategory.proj ℤ Gen.degree d (aeval (foamCell (some ℓ) [] .param [])
        (f S) * dotProd (some ℓ) (List.finRange m) S) = ∑ n ∈ Finset.range N,
          if 2 * (S.card : ℤ) + 4 * n = d then (f S).coeff n • decoration ℓ (S, n) else 0 :=
      fun S => by
        rw [aeval_eq_sum_range' (hN S), Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [smul_mul_assoc, map_smul, proj_of_mem (param_pow_mul_dotProd_mem n S)]
        split_ifs <;> first | omega | rfl | exact smul_zero _
    rw [Finset.sum_congr rfl fun S _ => hp S, ← Finset.sum_product', ← Finset.sum_filter,
      ← Finset.sum_filter_of_ne (p := fun p => ∀ j ∈ p.1, ℓ j = 1) fun p _ hp => hf p.1 fun h0 =>
        hp (by rw [h0, coeff_zero, zero_smul]), Finset.filter_filter,
      Finset.sum_subtype _ (p := fun p => (∀ j ∈ p.1, ℓ j = 1) ∧ 2 * (p.1.card : ℤ) + 4 * p.2 = d)
        fun p => ?_] at h
    · exact h
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
      exact ⟨fun h => ⟨h.2.2, h.2.1⟩, fun h => ⟨by have := h.2; omega, h.2, h.1⟩⟩
  refine ⟨_, hex, fun k hk => sub_eq_zero.1 (key _ ?_)⟩
  have h := sub_mem hex hk
  rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib] at h
  simpa only [Pi.sub_apply, sub_smul] using h

/-- **The foams between two shifts of an identity web** are free on the decorations of the degree
that is the difference of the shifts. -/
theorem nonempty_equiv_decorations (ℓ : Labels m) (s t : ℤ) :
    Nonempty (((Foam.web [] s rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) ⟶
      Foam.web [] t rfl) ≃+ (Decorations ℓ (s - t) → ℤ)) := by
  let := Fintype.ofFinite (Decorations ℓ (s - t))
  let N := cellsDeg (some ℓ) [] [] (s - t)
  let b (p : Decorations ℓ (s - t)) : N := ⟨_, decoration_mem p⟩
  let S : (Decorations ℓ (s - t) → ℤ) →+ N := AddMonoidHom.mk' (fun k => ∑ p, k p • b p)
    fun k k' => by simp [add_smul, Finset.sum_add_distrib]
  have hS : ∀ k, (S k : Cell m) = ∑ p, k p • decoration ℓ p.1 := fun k => by simp [S, b]
  let G : N →+ ((Foam.web [] s rfl : Foam.obj m (some ℓ) ⟶ Foam.obj m (some ℓ)) ⟶
    Foam.web [] t rfl) := homHom
  refine ⟨(AddEquiv.ofBijective (G.comp S) ⟨(injective_iff_map_eq_zero _).2 fun k hk => ?_,
    fun η => ?_⟩).symm⟩
  · have h : (S k : Cell m) ∈ foamIdeal (some ℓ) [] [] := (homOf_eq_zero_iff (hc := (S k).2)).1 hk
    rw [hS] at h
    exact (existsUnique_sum_decoration (zero_mem N)).unique (by simpa using neg_mem h) (by simp)
  · obtain ⟨c, hc, rfl⟩ := exists_homOf η
    obtain ⟨k, hk, -⟩ := existsUnique_sum_decoration hc
    exact ⟨k, (homOf_eq_iff (hd := (S k).2).2 ((hS k).symm ▸ hk)).symm⟩

end FurtherTheory.FreeFoam
