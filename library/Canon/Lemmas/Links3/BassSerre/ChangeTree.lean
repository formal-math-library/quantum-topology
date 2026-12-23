/-
The fundamental group of a graph of groups does not depend on the maximal tree.
-/
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Lemmas.Links3.BassSerre.MaximalTree

/-!
# The fundamental groups relative to two maximal trees are isomorphic

* `Published3.BassSerre.exists_changeTree`: the isomorphism.
-/

universe u

namespace Published3.BassSerre

variable {Γ : BassSerre.GraphOfGroups.{u}} {T T' : Set Γ.E}

/-- The homomorphism between fundamental groups that corrects the letters by elements `p v` at the
vertices. -/
def correct (p : Γ.V → FundamentalGroup Γ T')
    (hp : ∀ e ∈ T, p (Γ.head e) = p (Γ.tail e) * stableLetter T' (e, true)) :
    FundamentalGroup Γ T →* FundamentalGroup Γ T' :=
  lift (fun v => (MulAut.conj (p v)).toMonoidHom.comp (ofVertex T' v))
    (fun e => p (Γ.tail e) * stableLetter T' (e, true) * (p (Γ.head e))⁻¹)
    (fun e c => by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
        ← stableLetter_mul]
      simp [mul_assoc])
    (fun e he => by rw [hp e he, mul_inv_cancel])

theorem correct_ofVertex (p : Γ.V → FundamentalGroup Γ T')
    (hp : ∀ e ∈ T, p (Γ.head e) = p (Γ.tail e) * stableLetter T' (e, true)) (v : Γ.V)
    (g : Γ.vertexGroup v) : correct p hp (ofVertex T v g) = p v * ofVertex T' v g * (p v)⁻¹ :=
  lift_ofVertex ..

theorem correct_stableLetter (p : Γ.V → FundamentalGroup Γ T')
    (hp : ∀ e ∈ T, p (Γ.head e) = p (Γ.tail e) * stableLetter T' (e, true)) (e : Γ.E) :
    correct p hp (stableLetter T (e, true)) =
      p (Γ.tail e) * stableLetter T' (e, true) * (p (Γ.head e))⁻¹ :=
  lift_stableLetter ..

/-- Correcting twice is an inner automorphism. -/
theorem correct_correct (hT : IsMaximalTree Γ.tail Γ.head T) (p : Γ.V → FundamentalGroup Γ T')
    (hp : ∀ e ∈ T, p (Γ.head e) = p (Γ.tail e) * stableLetter T' (e, true))
    (q : Γ.V → FundamentalGroup Γ T)
    (hq : ∀ e ∈ T', q (Γ.head e) = q (Γ.tail e) * stableLetter T (e, true)) :
    ∃ r, ∀ x, correct q hq (correct p hp x) = r * x * r⁻¹ := by
  obtain ⟨⟨v₀⟩, hjoin, -⟩ := isMaximalTree_iff.1 hT
  let r : Γ.V → FundamentalGroup Γ T := fun v => correct q hq (p v) * q v
  have hr : ∀ v, r v = r v₀ := by
    intro v
    have h := hjoin v v₀
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => rfl
    | head h _ ih =>
      obtain ⟨e, he, h⟩ := h
      have : r (Γ.head e) = r (Γ.tail e) := by
        simp only [r]
        rw [hp e he, map_mul, correct_stableLetter, stableLetter_of_mem T he]
        simp [mul_assoc]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [← this, ih]
      · rw [this, ih]
  refine ⟨r v₀, fun x => DFunLike.congr_fun (f := (correct q hq).comp (correct p hp))
    (g := (MulAut.conj (r v₀)).toMonoidHom) (hom_ext (fun v g => ?_) fun e => ?_) x⟩
  · rw [← hr v]
    simp [correct_ofVertex, r, mul_assoc]
  · simp only [MonoidHom.comp_apply, correct_stableLetter, map_mul, map_inv,
      MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    rw [← hr (Γ.tail e)]
    nth_rewrite 2 [hr (Γ.tail e)]
    rw [← hr (Γ.head e)]
    simp [r, mul_assoc]

/-- The fundamental groups relative to two maximal trees are isomorphic, by an isomorphism that
takes the group of each vertex to a conjugate. -/
theorem exists_changeTree (hT : IsMaximalTree Γ.tail Γ.head T)
    (hT' : IsMaximalTree Γ.tail Γ.head T') :
    ∃ (F : FundamentalGroup Γ T ≃* FundamentalGroup Γ T') (p : Γ.V → FundamentalGroup Γ T'),
      ∀ v g, F (ofVertex T v g) = p v * ofVertex T' v g * (p v)⁻¹ := by
  obtain ⟨⟨v₀⟩, -, -⟩ := isMaximalTree_iff.1 hT
  obtain ⟨p, -, hp⟩ := hT.exists_potential (fun e => stableLetter T' (e, true)) v₀
  obtain ⟨q, -, hq⟩ := hT'.exists_potential (fun e => stableLetter T (e, true)) v₀
  obtain ⟨r, hr⟩ := correct_correct hT p hp q hq
  obtain ⟨s, hs⟩ := correct_correct hT' q hq p hp
  refine ⟨MulEquiv.ofBijective (correct p hp) ⟨?_, fun y => ?_⟩, p, correct_ofVertex p hp⟩
  · refine Function.Injective.of_comp (f := correct q hq) fun x y h => ?_
    simpa [hr] using h
  · exact ⟨correct q hq (s⁻¹ * y * s), by rw [hs]; simp [mul_assoc]⟩

end Published3.BassSerre
