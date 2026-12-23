/-
The groups of the vertices embed in the fundamental group of a graph of groups.
-/
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Lemmas.Links3.BassSerre.MaximalTree
import Mathlib.GroupTheory.Complement
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# The groups of the vertices embed in the fundamental group

`Published3.BassSerre.ofVertex_injective`: for a maximal tree `T` the homomorphism from the group of
a vertex to the fundamental group relative to `T` is injective.

The groups of the vertices act freely, with many orbits, on one large set `K`.  The two actions of
an edge group on `K` are isomorphic, since both are free with as many orbits; the isomorphisms are
the images of the letters, after a correction along the tree.
-/

universe u

namespace Published3.BassSerre

open Cardinal Function

section Free

variable {G C K : Type u} [Group G] [Group C] [Infinite K]

/-- The translations of a group on many copies of it. -/
def translation (G K : Type u) [Group G] : G →* Equiv.Perm (G × K) where
  toFun g := ⟨fun x => (x.1 * g⁻¹, x.2), fun x => (x.1 * g, x.2), fun x => by simp,
    fun x => by simp⟩
  map_one' := by ext x <;> simp
  map_mul' g h := by ext x <;> simp [mul_assoc]

/-- Under a subgroup, many copies of a group are as many copies of the subgroup. -/
theorem exists_equiv_translation {φ : C →* G} (hφ : Injective φ) (hK : mk G ≤ mk K) :
    ∃ σ : G × K ≃ C × K, ∀ c x, σ (translation G K (φ c) x) = translation C K c (σ x) := by
  obtain ⟨S, hS, h1⟩ := φ.range.exists_isComplement_left 1
  have : Nonempty (S × K ≃ K) := by
    rw [← Cardinal.eq, mk_prod, lift_id, lift_id]
    exact mul_eq_right (aleph0_le_mk K) ((mk_set_le S).trans hK) (mk_ne_zero_iff.2 ⟨⟨1, h1⟩⟩)
  obtain ⟨e⟩ := this
  let r : φ.range ≃* C := (MonoidHom.ofInjective hφ).symm
  refine ⟨(Equiv.prodCongr (hS.equiv.trans (Equiv.prodComm _ _)) (Equiv.refl K)).trans
    ((Equiv.prodAssoc _ _ _).trans (Equiv.prodCongr r.toEquiv e)), ?_⟩
  rintro c ⟨g, k⟩
  have hc : (φ c)⁻¹ ∈ φ.range := ⟨c⁻¹, map_inv φ c⟩
  have hr : r ⟨(φ c)⁻¹, hc⟩ = c⁻¹ := by
    rw [MulEquiv.symm_apply_eq]
    exact Subtype.ext (map_inv φ c).symm
  have h := hS.equiv_mul_right_of_mem (g := g) hc
  show (r (hS.equiv (g * (φ c)⁻¹)).2, e ((hS.equiv (g * (φ c)⁻¹)).1, k)) =
    (r (hS.equiv g).2 * c⁻¹, e ((hS.equiv g).1, k))
  rw [h, map_mul, hr]

end Free

/-- **The groups of the vertices embed** in the fundamental group relative to a maximal tree. -/
theorem ofVertex_injective {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}
    (hT : IsMaximalTree Γ.tail Γ.head T) (v : Γ.V) : Injective (ofVertex T v) := by
  let K : Type u := (Σ v, Γ.vertexGroup v) × ℕ
  have : Infinite K := by
    have : Nonempty (Σ v, Γ.vertexGroup v) := ⟨⟨v, 1⟩⟩
    infer_instance
  have hK : ∀ v, mk (Γ.vertexGroup v) ≤ mk K := fun v =>
    mk_le_of_injective (f := fun g => ((⟨v, g⟩, 0) : K)) fun g h hgh =>
      eq_of_heq (Sigma.mk.inj (Prod.mk.inj hgh).1).2
  -- every vertex group acts freely on `K`
  have hβ : ∀ v, Nonempty (Γ.vertexGroup v × K ≃ K) := fun v => by
    rw [← Cardinal.eq, mk_prod, lift_id, lift_id]
    exact mul_eq_right (aleph0_le_mk K) (hK v) (mk_ne_zero_iff.2 ⟨1⟩)
  let β := fun v => (hβ v).some
  let ρ : ∀ v, Γ.vertexGroup v →* Equiv.Perm K := fun v =>
    (β v).permCongrHom.toMonoidHom.comp (translation _ K)
  have hρ : ∀ v, Injective (ρ v) := fun v =>
    (β v).permCongrHom.injective.comp fun g h hgh => by
      have := congrArg Prod.fst (Equiv.congr_fun hgh (1, (⟨v, 1⟩, 0)))
      simpa [translation] using this
  -- the two actions of an edge group are isomorphic
  have hs : ∀ e, ∃ s : Equiv.Perm K, ∀ c,
      s * ρ (Γ.head e) (Γ.ω e c) * s⁻¹ = ρ (Γ.tail e) (Γ.α e c) := fun e => by
    obtain ⟨σ, hσ⟩ := exists_equiv_translation (K := K) (Γ.α_injective e) (hK _)
    obtain ⟨τ, hτ⟩ := exists_equiv_translation (K := K) (Γ.ω_injective e) (hK _)
    refine ⟨(β (Γ.head e)).symm.trans (τ.trans (σ.symm.trans (β (Γ.tail e)))), fun c => ?_⟩
    rw [mul_inv_eq_iff_eq_mul]
    ext1 x
    have h : σ.symm (translation _ K c (τ ((β (Γ.head e)).symm x))) =
        translation _ K (Γ.α e c) (σ.symm (τ ((β (Γ.head e)).symm x))) := by
      rw [Equiv.symm_apply_eq, hσ, Equiv.apply_symm_apply]
    simpa [ρ, hτ] using h
  choose s hs using hs
  obtain ⟨p, -, hp⟩ := hT.exists_potential s v
  let φ : FundamentalGroup Γ T →* Equiv.Perm K :=
    lift (fun v => (MulAut.conj (p v)).toMonoidHom.comp (ρ v))
      (fun e => p (Γ.tail e) * s e * (p (Γ.head e))⁻¹)
      (fun e c => by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, ← hs]
        simp [mul_assoc])
      (fun e he => by rw [hp e he, mul_inv_cancel])
  have hφ : Injective (φ ∘ ofVertex T v) := by
    have : φ ∘ ofVertex T v = MulAut.conj (p v) ∘ ρ v := funext fun g => lift_ofVertex ..
    rw [this]
    exact (MulAut.conj (p v)).injective.comp (hρ v)
  exact hφ.of_comp

end Published3.BassSerre
