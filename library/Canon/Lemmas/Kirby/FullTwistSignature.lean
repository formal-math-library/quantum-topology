/-
The signature of the closure of parallel strands with a full twist.
-/
import Canon.Lemmas.Kirby.ChargeRelation
import Canon.Lemmas.Kirby.SignatureBoundary

/-!
# A link whose signature is not the sum of its framings

Closing `n` parallel strands after a curl of the band gives `n` unknots of framing `±1`, any two
of which link once.  The linking matrix has all entries `±1`, of rank one, so the signature is
`±1` for every positive `n`, while the framings sum to `±n`.

## Main results

* `Kirby.KirbyDiagram.signature_closed_bundleKink`.
-/

noncomputable section

open Matrix

namespace Kirby.KirbyDiagram

/-- The values of the closure of a curled band: the signed square of the total charge. -/
theorem charges_closed_bundleKink {V S : Type*} [AddCommGroup V] [AddCommGroup S]
    (β : V →+ V →+ S) (p : Bool) (n : ℕ) (X Y : List V) (s : S) :
    charges β ((nestedCup n).comp (((bundleKink p n).tensor (KirbyDiagram.id n)).comp
        (nestedCap n))) X Y s ↔
      X = [] ∧ Y = [] ∧ ∃ u : List V, u.length = n ∧
        s = if p then β u.sum u.sum else -β u.sum u.sum := by
  constructor
  · rintro ⟨Z, _, _, rfl, hcup, Z', _, _, rfl, ⟨P, Q, P', Q', _, _, e, rfl, rfl, hk,
      rfl, hQ, rfl⟩, hcap⟩
    obtain ⟨rfl, rfl, u, hu, rfl⟩ := (charges_nestedCup β n _ _ _).1 hcup
    obtain ⟨rfl, rfl, -⟩ := (charges_nestedCap β n _ _ _).1 hcap
    obtain ⟨hP, rfl, rfl⟩ := (charges_bundleKink β p n _ _ _).1 hk
    obtain ⟨rfl, -⟩ := List.append_inj e (hu.trans hP.symm)
    exact ⟨rfl, rfl, u, hu, by simp⟩
  · rintro ⟨rfl, rfl, u, hu, rfl⟩
    refine ⟨u ++ u.reverse.map Neg.neg, 0, _, (zero_add _).symm,
      (charges_nestedCup β n _ _ _).2 ⟨rfl, rfl, u, hu, rfl⟩,
      u ++ u.reverse.map Neg.neg, _, 0, (add_zero _).symm,
      ⟨u, u.reverse.map Neg.neg, u, u.reverse.map Neg.neg, _, 0, rfl, rfl, (add_zero _).symm,
        (charges_bundleKink β p n _ _ _).2 ⟨hu, rfl, rfl⟩, rfl, by simp [hu], rfl⟩,
      (charges_nestedCap β n _ _ _).2 ⟨rfl, rfl, u, hu, rfl⟩⟩

/-- The signature of `n + 1` unknots of framing `±1` which link one another once is `±1`. -/
theorem signature_closed_bundleKink (p : Bool) (n : ℕ) :
    ((nestedCup (n + 1)).comp (((bundleKink p (n + 1)).tensor (KirbyDiagram.id (n + 1))).comp
        (nestedCap (n + 1)))).signature = if p then 1 else -1 := by
  let ℓ : (Fin (n + 1) → ℝ) →ₗ[ℝ] ℝ := ∑ k, LinearMap.proj k
  let L : LinearMap.BilinForm ℝ (Fin (n + 1) → ℝ) := (LinearMap.mul ℝ ℝ).compl₁₂ ℓ ℓ
  have hL : ∀ x y, L x y = ℓ x * ℓ y := fun x y => rfl
  have hℓ : ∀ x : Fin (n + 1) → ℝ, ℓ x = ∑ k, x k := fun x => by simp [ℓ, LinearMap.sum_apply]
  let e : Fin (n + 1) → ℝ := Pi.single 0 1
  have he : ℓ e = 1 := by simp [hℓ, e]
  have hpos : posIndex L ⊤ = 1 := by
    refine le_antisymm ?_ ?_
    · obtain ⟨U, hU, hp⟩ := exists_posIndex L ⊤
      let g : U →ₗ[ℝ] ℝ :=
        ℓ ∘ₗ (⊤ : Submodule ℝ (Fin (n + 1) → ℝ)).subtype ∘ₗ U.subtype
      have hg : Function.Injective g := fun u v huv => by
        by_contra hne
        have hu : g (u - v) = 0 := (LinearMap.map_sub g u v).trans (sub_eq_zero.2 huv)
        have h := hp (u - v) (sub_ne_zero.2 hne)
        rw [hL, show ℓ (((u - v : U) : ↥(⊤ : Submodule ℝ (Fin (n + 1) → ℝ))) : Fin (n + 1) → ℝ) = 0
          from hu] at h
        simp at h
      exact hU ▸ (LinearMap.finrank_le_finrank_of_injective hg).trans_eq (Module.finrank_self ℝ)
    · refine le_of_eq_of_le (Module.finrank_self ℝ).symm
        (le_posIndex (B := L) (W := ⊤) ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight e)
          (fun _ => trivial) fun t ht => ?_)
      simp [hL, he, mul_self_pos.2 ht]
  have hneg : posIndex (-L) ⊤ = 0 := by
    obtain ⟨U, hU, hp⟩ := exists_posIndex (-L) ⊤
    rw [← hU, (Submodule.eq_bot_iff U).2 fun u hu => ?_]
    · exact finrank_bot ℝ _
    by_contra hne
    have h := hp ⟨u, hu⟩ fun h => hne (congrArg Subtype.val h)
    simp only [LinearMap.neg_apply, hL] at h
    nlinarith [mul_self_nonneg (ℓ (u : Fin (n + 1) → ℝ))]
  rw [signature_eq_of_exists_iff _ (if p then L else -L) ⊤ fun N P => ?_]
  · have hnn : -(-L) = L := LinearMap.ext₂ fun x y => neg_neg (L x y)
    cases p <;> simp [hpos, hneg, hnn]
  have hval : ∀ r : Fin N → Fin (n + 1) → ℝ,
      (if p then outerProduct N (columns r).sum (columns r).sum
        else -outerProduct N (columns r).sum (columns r).sum) =
          Matrix.of fun i j => (if p then L else -L) (r i) (r j) := fun r => by
    ext i j
    cases p <;> simp [sum_columns, outerProduct_apply, hL, hℓ]
  constructor
  · rintro ⟨G, h, hP⟩
    obtain ⟨-, -, u, hu, rfl⟩ := (charges_closed_bundleKink _ p (n + 1) _ _ _).1 h
    obtain ⟨r, rfl⟩ := eq_columns u hu
    exact ⟨r, fun _ => trivial, hval r ▸ hP⟩
  · rintro ⟨r, -, hP⟩
    exact ⟨_, (charges_closed_bundleKink _ p (n + 1) _ _ _).2 ⟨List.ofFn_zero, List.ofFn_zero,
      columns r, List.length_ofFn .., rfl⟩, (hval r).symm ▸ hP⟩

end Kirby.KirbyDiagram

end
