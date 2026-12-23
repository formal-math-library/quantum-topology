/-
Split extensions of monoids of units, and the reduced free group on one letter.
-/
import Canon.Knot.DiscStringLink.Splitting
import Canon.Lemmas.GroupTheory.ReducedFree.Deletion
import Mathlib.Algebra.Group.Units.Equiv

/-!
# Split extensions

A monoid all of whose elements are units, with a homomorphism that has a right inverse, is the
semidirect product of the kernel by the image.

## Main results

* `LinkHomotopy.exists_semidirect`: the semidirect decomposition.
* `LinkHomotopy.isIterated_of_split`: the step of the iterated decomposition.
* `LinkHomotopy.nonempty_reducedFreeGroup_one_equiv`: `RF(1)` is infinite cyclic.
-/

open Function

noncomputable section

namespace LinkHomotopy

variable {H Q N : Type*} [Monoid H] [Monoid Q] [Group N]

/-- A monoid whose elements are units is isomorphic to its group of units. -/
def unitsEquiv (hH : ∀ x : H, IsUnit x) : H ≃* Hˣ where
  toFun x := (hH x).unit
  invFun u := u
  left_inv x := (hH x).unit_spec
  right_inv u := Units.ext (hH _).unit_spec
  map_mul' x y := Units.ext (by simp)

/-- A split extension of a monoid of units is a semidirect product. -/
theorem exists_semidirect (hH : ∀ x : H, IsUnit x) (δ : H →* Q) (s : Q →* H)
    (hs : ∀ q, δ (s q) = q) (θ : N →* H) (hθ : Injective θ)
    (hker : ∀ x, δ x = 1 ↔ x ∈ Set.range θ) :
    ∃ (φ : Qˣ →* MulAut N) (Ψ : SemidirectProduct N Qˣ φ ≃* H),
      (∀ a, Ψ (.inl a) = θ a) ∧ ∀ q : Qˣ, Ψ (.inr q) = s q := by
  let U := unitsEquiv hH
  let f : N →* Hˣ := U.toMonoidHom.comp θ
  let g : Qˣ →* Hˣ := Units.map s
  have hf : Injective f := U.injective.comp hθ
  have hfv : ∀ a, (f a : H) = θ a := fun a => (hH _).unit_spec
  have hmem : ∀ (q : Qˣ) (a : N), ∃ b, f b = g q * f a * (g q)⁻¹ := fun q a => by
    obtain ⟨b, hb⟩ : (s q * θ a * s ↑q⁻¹ : H) ∈ Set.range θ := (hker _).1 <| by
      simp [hs, (hker (θ a)).2 ⟨a, rfl⟩]
    exact ⟨b, Units.ext <| by simp [hfv, hb, g]⟩
  choose b hb using hmem
  let φ : Qˣ →* MulAut N :=
    MonoidHom.mk' (fun q =>
      { toFun := b q
        invFun := b q⁻¹
        left_inv := fun a => hf (by rw [hb, hb, map_inv]; group)
        right_inv := fun a => hf (by rw [hb, hb, map_inv]; group)
        map_mul' := fun a a' => hf (by rw [map_mul, hb, hb, hb, map_mul]; group) })
      fun q q' => MulEquiv.ext fun a => hf <| by
        show f (b (q * q') a) = f (b q (b q' a))
        rw [hb, hb, hb, map_mul]; group
  let Φ : SemidirectProduct N Qˣ φ →* Hˣ :=
    SemidirectProduct.lift f g fun q => MonoidHom.ext fun a => hb q a
  have hΦ : Bijective Φ := by
    refine ⟨(injective_iff_map_eq_one Φ).2 fun x hx => ?_, fun u => ?_⟩
    · have hx' : f x.left * g x.right = 1 := hx
      have h1 : x.right = 1 := Units.ext <| by
        have := congrArg (fun u : Hˣ => δ u) hx'
        simpa [g, hfv, hs, (hker (θ x.left)).2 ⟨_, rfl⟩] using this
      rw [h1, map_one, mul_one] at hx'
      exact SemidirectProduct.ext ((injective_iff_map_eq_one f).1 hf _ hx') h1
    · let q : Qˣ := Units.map δ u
      obtain ⟨a, ha⟩ : (u * (g q)⁻¹ : Hˣ).1 ∈ Set.range θ := (hker _).1 <| by
        show δ (u * s (δ ↑u⁻¹)) = 1
        rw [map_mul, hs, ← map_mul, Units.mul_inv, map_one]
      exact ⟨⟨a, q⟩, show f a * g q = u by
        rw [show f a = u * (g q)⁻¹ from Units.ext ((hfv a).trans ha)]
        group⟩
  refine ⟨φ, (MulEquiv.ofBijective Φ hΦ).trans U.symm, fun a => ?_, fun q => ?_⟩
  · show ((Φ (.inl a) : Hˣ) : H) = θ a
    rw [SemidirectProduct.lift_inl]
    exact hfv a
  · show ((Φ (.inr q) : Hˣ) : H) = s q
    rw [SemidirectProduct.lift_inr]
    rfl

/-- Being an iterated semidirect product of reduced free groups is invariant under isomorphism. -/
theorem isIterated_congr : ∀ {m : ℕ} {G G' : Type} [Monoid G] [Monoid G'],
    (G ≃* G') → IsIteratedReducedFreeSemidirect m G → IsIteratedReducedFreeSemidirect m G'
  | 0, _, _, _, _, e, h => @Equiv.subsingleton _ _ e.symm.toEquiv h
  | _ + 1, _, _, _, _, e, ⟨Q, hQ, φ, h, ⟨Ψ⟩⟩ => ⟨Q, hQ, φ, h, ⟨e.symm.trans Ψ⟩⟩

/-- A semidirect product of a reduced free group by an iterated one is iterated. -/
theorem isIterated_of_split {m : ℕ} {G Q : Type} [Monoid G] [Monoid Q]
    (hQ : ∀ q : Q, IsUnit q) (h : IsIteratedReducedFreeSemidirect m Q)
    (φ : Qˣ →* MulAut (ReducedFreeGroup (Fin m)))
    (Ψ : SemidirectProduct (ReducedFreeGroup (Fin m)) Qˣ φ ≃* G) :
    IsIteratedReducedFreeSemidirect (m + 1) G :=
  ⟨Qˣ, inferInstance, φ, isIterated_congr (unitsEquiv hQ) h, ⟨Ψ.symm⟩⟩

/-- An iterated product with one step is trivial. -/
theorem subsingleton_of_isIterated_one {G : Type} [Monoid G]
    (h : IsIteratedReducedFreeSemidirect 1 G) : Subsingleton G := by
  obtain ⟨Q, hQ, φ, (h0 : Subsingleton Q), ⟨Ψ⟩⟩ := h
  have : Subsingleton (SemidirectProduct (ReducedFreeGroup (Fin 0)) Q φ) :=
    ⟨fun x y => SemidirectProduct.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)⟩
  exact Ψ.toEquiv.subsingleton

/-- The reduced free group on one letter is infinite cyclic. -/
theorem nonempty_reducedFreeGroup_one_equiv :
    Nonempty (ReducedFreeGroup (Fin 1) ≃* Multiplicative ℤ) := by
  let f : ReducedFreeGroup (Fin 1) →* Multiplicative ℤ :=
    ReducedFreeGroup.lift (fun _ => Multiplicative.ofAdd 1) fun _ _ => Commute.all _ _
  refine ⟨MonoidHom.toMulEquiv f (zpowersHom _ (ReducedFreeGroup.mk _ (FreeGroup.of 0)))
    (ReducedFreeGroup.hom_ext fun i => ?_) (MonoidHom.ext_mint ?_)⟩
  · obtain rfl := Subsingleton.elim i 0
    simp [f, ReducedFreeGroup.lift_mk]
  · simp [f, ReducedFreeGroup.lift_mk]

end LinkHomotopy

end
