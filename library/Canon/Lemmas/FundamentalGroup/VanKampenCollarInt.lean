/-
A space cut along a two-sided collar into a simply connected piece.
-/
import Canon.Lemmas.FundamentalGroup.VanKampenCollar
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A connected collar whose complement is simply connected

Let `Φ` be an open embedding of `B × ℝ` into a space `X`, with `B` path-connected, and let `U` be
an open simply connected set whose complement is the image of the height `0`.  Then the crossings
of the collar count the fundamental group: it is infinite cyclic at every base point.

## Main results

* `VanKampen.exists_crossingCount`: the count of crossings, a multiplicative homotopy invariant
  function on paths that is bijective on the homotopy classes of loops.
* `VanKampen.nonempty_mulEquiv_int_of_collar`: the fundamental group is infinite cyclic.
-/

open Set Topology unitInterval MulOpposite

namespace VanKampen

variable {X B : Type*} [TopologicalSpace X] [TopologicalSpace B] {Φ : B × ℝ → X} {U : Set X}

/-- A space cut by a two-sided collar into a path-connected piece is path-connected. -/
theorem pathConnectedSpace_of_cut (hΦ : IsOpenEmbedding Φ)
    (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0}) (hUc : IsPathConnected U) :
    PathConnectedSpace X := by
  obtain ⟨x₀, hx₀⟩ := hUc.nonempty
  obtain ⟨η, -, -⟩ := exists_connecting_paths_of_cut hΦ hcut hUc hx₀
  exact ⟨⟨x₀⟩, fun x y => ⟨(η x).symm.trans (η y)⟩⟩

/-- **The count of crossings.**  Let `Φ` be an open embedding of `B × ℝ` into `X`, with `B`
path-connected, and `U` an open simply connected set whose complement is the image of the height
`0`.  There is a multiplicative homotopy invariant function on the paths of `X` with values in
`ℤ` that vanishes on the paths inside `U` and is `1` on the vertical paths that cross the collar
from the height `1` to the height `-1`; a loop on which it vanishes is null homotopic, and at
every point it takes every value on some loop. -/
theorem exists_crossingCount [PathConnectedSpace B] (hΦ : IsOpenEmbedding Φ)
    (hU : IsOpen U) (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0}) (hUs : IsSimplyConnected U) :
    ∃ Θ : ∀ a b : X, Path a b → Multiplicative ℤ,
      (∀ {a b c : X} (p : Path a b) (q : Path b c), Θ _ _ (p.trans q) = Θ _ _ p * Θ _ _ q) ∧
      (∀ {a b : X} (p q : Path a b), p.Homotopic q → Θ _ _ p = Θ _ _ q) ∧
      (∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → Θ _ _ p = 1) ∧
      (∀ b, Θ _ _ ((vertPath b 1 (-1)).map hΦ.continuous) = Multiplicative.ofAdd (1 : ℤ)) ∧
      (∀ (x : X) (l : Path x x), Θ _ _ l = 1 → l.Homotopic (Path.refl x)) ∧
      ∀ (x : X) (n : Multiplicative ℤ), ∃ l : Path x x, Θ _ _ l = n := by
  obtain ⟨Θ, hΘU, hΘv, hΘm, hΘh⟩ := exists_extension_of_collar hΦ hU hcut
    (Θ := fun (a b : X) (_ : Path a b) => (1 : Multiplicative ℤ))
    (τ := fun _ : B => Multiplicative.ofAdd (1 : ℤ))
    ⟨fun _ _ _ _ => (one_mul 1).symm, fun _ _ _ _ _ => rfl⟩ (fun _ => by simp)
  obtain ⟨x₀, hx₀⟩ := hUs.isPathConnected.nonempty
  obtain ⟨η, hηU, hη₀⟩ := exists_connecting_paths_of_cut hΦ hcut hUs.isPathConnected hx₀
  -- loops at the base point through the identity homomorphism
  let G := homFun η (MonoidHom.id (FundamentalGroup X x₀))
  have hGm : ∀ {a b c : X} (p : Path a b) (q : Path b c),
      G _ _ (p.trans q) = G _ _ p * G _ _ q := homFun_trans η _
  have hGh : ∀ {a b : X} (p q : Path a b), p.Homotopic q → G _ _ p = G _ _ q :=
    homFun_eq_of_homotopic η _
  have hGU : ∀ {a b : X} (p : Path a b), (∀ t, p t ∈ U) → G _ _ p = 1 := by
    intro a b p hp
    have hm : ∀ t, conjLoop η p t ∈ U := conjLoop_mem hηU hp
    obtain ⟨F, -⟩ := (isSimplyConnected_iff_exists_homotopy_refl_forall_mem.1 hUs).2 x₀ _ hm
    exact congrArg op (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 ⟨F⟩))
  obtain ⟨b₀⟩ := PathConnectedSpace.nonempty (X := B)
  set s := G _ _ ((vertPath b₀ 1 (-1)).map hΦ.continuous) with hs
  have hGv : ∀ b, G _ _ ((vertPath b 1 (-1)).map hΦ.continuous) = s := by
    intro b
    have sq := strip_square (Ξ := fun y y' (γ : Path y y') => G _ _ (γ.map hΦ.continuous))
      (fun p q => by rw [Path.map_trans, hGm])
      (fun p q h => hGh _ _ (h.map ⟨Φ, hΦ.continuous⟩))
      (PathConnectedSpace.somePath b₀ b) 1 (-1)
    rw [hGU ((levelPath 1 (PathConnectedSpace.somePath b₀ b)).map hΦ.continuous)
        fun t => (apply_mem_iff_of_cut hΦ hcut _).2 (show (1 : ℝ) ≠ 0 from one_ne_zero),
      hGU ((levelPath (-1) (PathConnectedSpace.somePath b₀ b)).map hΦ.continuous)
        fun t => (apply_mem_iff_of_cut hΦ hcut _).2
        (show (-1 : ℝ) ≠ 0 from neg_ne_zero.2 one_ne_zero), one_mul, mul_one] at sq
    exact sq
  have key : ∀ {a b : X}, a ∈ U → b ∈ U → ∀ p : Path a b,
      G _ _ p = s ^ Multiplicative.toAdd (Θ _ _ p) := by
    intro a b ha hb p
    refine extension_unique_of_collar hΦ hU hcut (Ψ' := fun a b p =>
      s ^ Multiplicative.toAdd (Θ a b p)) hGm hGh ?_ ?_ ?_ ?_ ha hb p
    · intro a b c p q
      rw [hΘm, toAdd_mul, zpow_add]
    · intro a b p q h
      rw [hΘh p q h]
    · intro a b p hp
      rw [hGU p hp, hΘU p hp, toAdd_one, zpow_zero]
    · intro b
      rw [hGv b, hΘv b, toAdd_ofAdd, zpow_one]
  have hinj₀ : ∀ l : Path x₀ x₀, Θ _ _ l = 1 → l.Homotopic (Path.refl x₀) := by
    intro l hl
    have h := key hx₀ hx₀ l
    rw [hl, toAdd_one, zpow_zero] at h
    have h' : G _ _ l = op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) :=
      homFun_loop hη₀ _ l
    rw [h', ← op_one] at h
    exact Path.Homotopic.Quotient.eq.1 (op_injective h)
  have hconj : ∀ {x : X} (l : Path x x),
      Θ _ _ ((η x).trans (l.trans (η x).symm)) = Θ _ _ l := by
    intro x l
    rw [hΘm, hΘm, map_symm_of_mul hΘm hΘh, mul_comm (Θ _ _ l), mul_inv_cancel_left]
  refine ⟨Θ, hΘm, hΘh, hΘU, hΘv, fun x l hl => ?_, fun x n => ?_⟩
  · have h : Path.Homotopic.Quotient.mk ((η x).trans (l.trans (η x).symm)) =
        Path.Homotopic.Quotient.mk (Path.refl x₀) :=
      Path.Homotopic.Quotient.eq.2 (hinj₀ _ (by rw [hconj, hl]))
    refine Path.Homotopic.Quotient.eq.1 ?_
    simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_refl] at h ⊢
    have h2 := congrArg (fun c => ((Path.Homotopic.Quotient.mk (η x)).symm.trans c).trans
      (Path.Homotopic.Quotient.mk (η x))) h
    simp only [← Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
      Path.Homotopic.Quotient.refl_trans] at h2
    simpa [Path.Homotopic.Quotient.trans_assoc] using h2
  · let hom : FundamentalGroup X x →* Multiplicative ℤ :=
      MonoidHom.mk' (fun c => Quotient.liftOn c (fun l : Path x x => Θ _ _ l)
        fun l l' h => hΘh l l' h) (by
          intro c c'
          induction c using Quotient.inductionOn with | _ l =>
          induction c' using Quotient.inductionOn with | _ l' =>
          change Θ _ _ (l'.trans l) = Θ _ _ l * Θ _ _ l'
          rw [hΘm, mul_comm])
    have hone : ∃ c, hom c = Multiplicative.ofAdd (1 : ℤ) := by
      let β := (η (Φ (b₀, 1))).trans
        (((vertPath b₀ 1 (-1)).map hΦ.continuous).trans (η (Φ (b₀, -1))).symm)
      refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
        ((η x).symm.trans (β.trans (η x)))), ?_⟩
      change Θ _ _ ((η x).symm.trans (β.trans (η x))) = _
      have e1 : Θ _ _ (η (Φ (b₀, 1))) = 1 :=
        hΘU _ (hηU _ ((apply_mem_iff_of_cut hΦ hcut _).2 one_ne_zero))
      have e2 : Θ _ _ (η (Φ (b₀, -1))) = 1 :=
        hΘU _ (hηU _ ((apply_mem_iff_of_cut hΦ hcut _).2 (neg_ne_zero.2 one_ne_zero)))
      rw [hΘm, hΘm, hΘm, hΘm, map_symm_of_mul hΘm hΘh, map_symm_of_mul hΘm hΘh, hΘv, e1, e2]
      simp [mul_comm]
    obtain ⟨c, hc⟩ := hone
    have hn : hom (c ^ Multiplicative.toAdd n) = n := by
      rw [map_zpow, hc, ← ofAdd_zsmul, smul_eq_mul, mul_one, ofAdd_toAdd]
    generalize c ^ Multiplicative.toAdd n = d at hn
    induction d using Quotient.inductionOn with | _ l =>
    exact ⟨l, hn⟩

/-- A space cut by a connected two-sided collar into a simply connected piece has infinite cyclic
fundamental group at every base point. -/
theorem nonempty_mulEquiv_int_of_collar [PathConnectedSpace B] (hΦ : IsOpenEmbedding Φ)
    (hU : IsOpen U) (hcut : Uᶜ = Φ '' {z : B × ℝ | z.2 = 0}) (hUs : IsSimplyConnected U) (x : X) :
    Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) := by
  obtain ⟨Θ, hm, hh, -, -, hinj, hsurj⟩ := exists_crossingCount hΦ hU hcut hUs
  let hom : FundamentalGroup X x →* Multiplicative ℤ :=
    MonoidHom.mk' (fun c => Quotient.liftOn c (fun l : Path x x => Θ _ _ l)
      fun l l' h => hh l l' h) (by
        intro c c'
        induction c using Quotient.inductionOn with | _ l =>
        induction c' using Quotient.inductionOn with | _ l' =>
        change Θ _ _ (l'.trans l) = Θ _ _ l * Θ _ _ l'
        rw [hm, mul_comm])
  refine ⟨MulEquiv.ofBijective hom ⟨(injective_iff_map_eq_one _).2 fun c hc => ?_, fun n => ?_⟩⟩
  · induction c using Quotient.inductionOn with | _ l =>
    exact Quotient.sound (hinj x l hc)
  · obtain ⟨l, hl⟩ := hsurj x n
    exact ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l), hl⟩

end VanKampen
