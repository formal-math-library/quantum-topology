/-
Potentials on the Bass–Serre tree.
-/
import Canon.Lemmas.Links3.BassSerre.FundamentalGroup
import Canon.Lemmas.Links3.BassSerre.MaximalTree
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Potentials on the Bass–Serre tree

`Published3.BassSerre.exists_cosetPotential`: elements of a commutative group on the edges of the
Bass–Serre tree are differences of elements on the vertices.  An edge is given here by an edge `e`
of the graph of groups and an element of the fundamental group, and a vertex by a vertex of the
graph of groups and an element of the fundamental group.

The elements on the edges give a homomorphism from the fundamental group to the semidirect product
of itself with the functions on it, and the homomorphism gives the elements on the vertices.
-/

universe u

namespace Published3.BassSerre

variable {G A : Type*} [Group G] [CommGroup A]

/-- The right translations of the functions on a group. -/
def translateFun (G A : Type*) [Group G] [CommGroup A] : G →* MulAut (G → A) where
  toFun h :=
    { toFun := fun f g => f (g * h)
      invFun := fun f g => f (g * h⁻¹)
      left_inv := fun f => by simp
      right_inv := fun f => by simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext; simp
  map_mul' h k := by ext; simp [mul_assoc]

@[simp]
theorem translateFun_apply (h : G) (f : G → A) (g : G) : translateFun G A h f g = f (g * h) :=
  rfl

variable {Γ : BassSerre.GraphOfGroups.{u}} {T : Set Γ.E}

/-- Elements of a commutative group on the edges of the Bass–Serre tree are differences of elements
on the vertices. -/
theorem exists_cosetPotential (hT : IsMaximalTree Γ.tail Γ.head T)
    (ε : Γ.E → FundamentalGroup Γ T → A)
    (hε : ∀ e g c, ε e (g * ofVertex T (Γ.tail e) (Γ.α e c)) = ε e g) :
    ∃ p : Γ.V → FundamentalGroup Γ T → A,
      (∀ v g h, p v (g * ofVertex T v h) = p v g) ∧
      ∀ e g, p (Γ.head e) (g * stableLetter T (e, true)) = p (Γ.tail e) g * ε e g := by
  obtain ⟨⟨v₀⟩, -, -⟩ := isMaximalTree_iff.1 hT
  obtain ⟨q, -, hq⟩ := hT.exists_potential ε v₀
  let i : (FundamentalGroup Γ T → A) →* _ ⋊[translateFun (FundamentalGroup Γ T) A] _ :=
    SemidirectProduct.inl
  let j : FundamentalGroup Γ T →* _ ⋊[translateFun (FundamentalGroup Γ T) A] _ :=
    SemidirectProduct.inr
  let t : Γ.E → _ ⋊[translateFun (FundamentalGroup Γ T) A] _ :=
    fun e => i (ε e) * j (stableLetter T (e, true))
  have ht : ∀ e c, t e * j (ofVertex T (Γ.head e) (Γ.ω e c)) * (t e)⁻¹ =
      j (ofVertex T (Γ.tail e) (Γ.α e c)) := fun e c => by
    rw [mul_inv_eq_iff_eq_mul]
    refine SemidirectProduct.ext (funext fun g => ?_) ?_
    · simp [t, i, j, hε]
    · simp [t, i, j, ← stableLetter_mul]
  let s : FundamentalGroup Γ T →* _ ⋊[translateFun (FundamentalGroup Γ T) A] _ :=
    lift (fun v => (MulAut.conj (i (q v))).toMonoidHom.comp (j.comp (ofVertex T v)))
      (fun e => i (q (Γ.tail e)) * t e * (i (q (Γ.head e)))⁻¹)
      (fun e c => by
        simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
        rw [← ht]
        simp only [mul_assoc, mul_inv_rev, inv_inv, inv_mul_cancel_left])
      (fun e he => by
        simp only [t]
        rw [stableLetter_of_mem T he true, map_one, mul_one, ← map_mul, hq e he, mul_inv_cancel])
  have hs : ∀ g, (s g).right = g := DFunLike.congr_fun
    (f := SemidirectProduct.rightHom.comp s) (g := MonoidHom.id _)
    (hom_ext (fun v g => by simp [s, i, j]) fun e => by simp [s, i, j, t])
  have hv : ∀ v h, s (ofVertex T v h) = i (q v) * j (ofVertex T v h) * (i (q v))⁻¹ :=
    fun v h => lift_ofVertex ..
  have he : ∀ e, s (stableLetter T (e, true)) = i (q (Γ.tail e)) * t e * (i (q (Γ.head e)))⁻¹ :=
    fun e => lift_stableLetter ..
  refine ⟨fun v g => (s g).left 1 * q v g, fun v g h => ?_, fun e g => ?_⟩
  · beta_reduce
    rw [map_mul, SemidirectProduct.mul_left, hs, hv]
    simp [i, j, mul_assoc]
  · beta_reduce
    rw [map_mul, SemidirectProduct.mul_left, hs, he]
    simp [i, j, t, mul_assoc]

end Published3.BassSerre
