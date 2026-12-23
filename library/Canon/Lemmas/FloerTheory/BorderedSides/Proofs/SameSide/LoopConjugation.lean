/-
Values of local cocycles on freely homotopic loops, and a cocycle that sees every loop once.
-/
import Canon.Lemmas.Covering.RetractionHomotopy
import Canon.Lemmas.Covering.SemilocallySimplyConnected
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.SameSide.LoopValues

/-!
# Loops and conjugation

Along a free homotopy of loops the value of a local cocycle changes by conjugation with the value
along the track of the base point.  A path connected space with small null-homotopic loops has a
local cocycle whose holonomy is a bijection: the classes of short paths closed up to the base
point, brought by a potential into the image of the holonomy.

## Main results

* `IsLocalCocycle.holonomy_eq_conj_of_homotopy`.
* `IsLocalCocycle.exists_bijective_holonomy`.
-/

open Set Filter Topology Function
open scoped unitInterval

noncomputable section

namespace IsLocalCocycle

variable {X G : Type*} [TopologicalSpace X] [Group G] {φ : X → X → G}

omit [TopologicalSpace X] in
/-- Values carried along stay so after a translation from the right. -/
theorem Follows.mul_right {T : Type*} [TopologicalSpace T] {γ : T → X} {ν : T → G}
    (h : Follows φ γ ν) (a : G) : Follows φ γ fun t => ν t * a := fun t =>
  (h t).mono fun s hs => by
    simp only [smul_eq_mul] at hs ⊢
    rw [hs, mul_assoc]

/-- **Free homotopies conjugate.** The values on two loops at the ends of a homotopy differ by
the value along the track of the base point. -/
theorem holonomy_eq_conj_of_homotopy (hφ : IsLocalCocycle φ) {x y : X} {a : Path x x}
    {b : Path y y} {τ : Path x y} (K : C(I × I, X)) (ha : ∀ t, K (t, 0) = a t)
    (hb : ∀ t, K (t, 1) = b t) (h0 : ∀ r, K (0, r) = τ r) (h1 : ∀ r, K (1, r) = τ r) {w : I → G}
    (hw : Follows φ τ w) :
    hφ.holonomy y (Path.Homotopic.Quotient.mk b) =
      (w 1 * (w 0)⁻¹) * hφ.holonomy x (Path.Homotopic.Quotient.mk a) * (w 1 * (w 0)⁻¹)⁻¹ := by
  have := FloerAnalysis.locallyConnectedSpace_unitInterval
  obtain ⟨ν, hν, -⟩ := hφ.exists_follows a.continuous (1 : G)
  choose μ hμ hμ0 using fun t : I =>
    hφ.exists_follows (γ := fun r => K (t, r)) (by fun_prop) (ν t)
  have hrow : Follows φ (fun t => K (t, 0)) fun t => μ t 0 := by
    simpa [hμ0, ha] using hν
  have hall := hφ.follows_prod_of_row (F := K) (ν := fun q => μ q.1 q.2) K.continuous hμ
    (s₀ := 0) hrow
  have hend : Follows φ b fun t => μ t 1 := by
    simpa [comp_def, hb] using hall.comp (f := fun t : I => (t, (1 : I))) (by fun_prop)
  have side : ∀ e : I, (∀ r, K (e, r) = τ r) → μ e 1 = w 1 * (w 0)⁻¹ * ν e := by
    intro e he
    have h : Follows φ τ (μ e) := by simpa [he] using hμ e
    rw [h.eq (hw.mul_right ((w 0)⁻¹ * ν e)) (s₀ := 0) (by simp [hμ0 e]), mul_assoc]
  rw [hφ.holonomy_eq_of_follows hend, hφ.holonomy_eq_of_follows hν, side 0 h0, side 1 h1]
  group

/-- A cocycle with injective holonomy changes by a potential to one with bijective holonomy. -/
theorem exists_bijective_of_injective {F : Type} [TopologicalSpace F] [PathConnectedSpace F]
    [LocallyPathConnectedSpace F] {G : Type} [Group G] {φ : F → F → G} (hφ : IsLocalCocycle φ)
    (z : F) (hinj : Injective (hφ.holonomy z)) :
    ∃ (Γ : Type) (_ : Group Γ) (χ : F → F → Γ) (hχ : IsLocalCocycle χ),
      Bijective (hχ.holonomy z) := by
  classical
  -- the values along paths
  let T : ∀ {x y : F}, Path x y → G := fun {x y} c =>
    (hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk c) ⟨⟨x, 1⟩, rfl⟩).1.value
  have hT : ∀ {x y w : F} (c : Path x y) (d : Path y w), T (c.trans d) = T c * T d := by
    intro x y w c d
    show (hφ.isCoveringMap.monodromy _ _).1.value = _
    rw [Path.Homotopic.Quotient.mk_trans, hφ.isCoveringMap.monodromy_trans_apply]
    simp only [T]
    generalize hp : hφ.isCoveringMap.monodromy (Path.Homotopic.Quotient.mk c) ⟨⟨x, 1⟩, rfl⟩ = p
    obtain ⟨⟨q, g⟩, hq⟩ := p
    obtain rfl : q = y := hq
    exact hφ.monodromy_mul_left _ g
  have hTsymm : ∀ {x y : F} (c : Path x y), T c.symm = (T c)⁻¹ := by
    intro x y c
    refine eq_inv_of_mul_eq_one_right ?_
    rw [← hT]
    show (hφ.isCoveringMap.monodromy _ _).1.value = 1
    rw [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.trans_symm, hφ.isCoveringMap.monodromy_refl]
    rfl
  set R := (hφ.holonomy z).range
  have hTmem : ∀ c : Path z z, T c ∈ R := fun c =>
    (inv_mem_iff (H := R)).1 ⟨Path.Homotopic.Quotient.mk c, rfl⟩
  have hp : ∀ x, ∃ _ : Path z x, True := fun x => ⟨PathConnectedSpace.somePath z x, trivial⟩
  choose p _ using hp
  let v : F → G := fun x => T (p x)
  let χ₀ : F → F → G := fun x y => v x * φ x y * (v y)⁻¹
  have hnear : ∀ x, ∀ᶠ y in 𝓝 x, χ₀ x y ∈ R := fun x => by
    obtain ⟨U, hU, hUo, hxU⟩ := eventually_nhds_iff.1 (hφ.trans x)
    filter_upwards [pathComponentIn_mem_nhds (hUo.mem_nhds hxU)] with y hy
    obtain ⟨c, hc⟩ := hy
    have hseg : T c = φ x y := by
      have h := hφ.monodromy_mk c (fun t => φ x (c t)) fun t =>
        (c.continuous.tendsto t).eventually (hU _ (hc t))
      simp only [c.source, c.target, hφ.self] at h
      exact congrArg Total.value h
    have h := hTmem (((p x).trans c).trans (p y).symm)
    rwa [hT, hT, hTsymm, hseg] at h
  let χ : F → F → R := fun x y => if h : χ₀ x y ∈ R then ⟨χ₀ x y, h⟩ else 1
  have hval : ∀ {x y}, χ₀ x y ∈ R → (χ x y : G) = χ₀ x y := fun h => by
    simp only [χ, dif_pos h]
  have hχ : IsLocalCocycle χ := by
    refine ⟨fun x => Subtype.ext ?_, fun x => ?_⟩
    · rw [hval (by simp [χ₀, hφ.self])]
      simp [χ₀, hφ.self]
    · filter_upwards [hφ.trans x, hnear x, eventually_eventually_nhds.2 (hnear x)] with y hy hxy hy'
      filter_upwards [hy, hy', hnear y] with w hw hxw hyw
      refine Subtype.ext ?_
      rw [Subgroup.coe_mul, hval hxy, hval hxw, hval hyw]
      simp [χ₀, hw, mul_assoc]
  refine ⟨R, inferInstance, χ, hχ, ?_⟩
  have key : ∀ c : Path z z, (hχ.holonomy z (Path.Homotopic.Quotient.mk c) : G) =
      v z * hφ.holonomy z (Path.Homotopic.Quotient.mk c) * (v z)⁻¹ := by
    intro c
    obtain ⟨ν, hν, -⟩ := hχ.exists_follows c.continuous (1 : R)
    have hμ : Follows φ c fun t => (v (c t))⁻¹ * (ν t : G) := fun t => by
      filter_upwards [hν t, (c.continuous.tendsto t).eventually (hnear (c t))] with s hs hs'
      show _ = φ (c t) (c s) * ((v (c s))⁻¹ * (ν s : G))
      rw [hs, smul_eq_mul, Subgroup.coe_mul, hval hs']
      simp [χ₀, mul_assoc]
    rw [hχ.holonomy_eq_of_follows hν, hφ.holonomy_eq_of_follows hμ]
    simp [mul_assoc]
  refine ⟨fun A B h => ?_, fun r => ?_⟩
  · obtain ⟨a, rfl⟩ := Quotient.exists_rep A
    obtain ⟨b, rfl⟩ := Quotient.exists_rep B
    refine hinj (mul_left_cancel (a := v z) (mul_right_cancel (b := (v z)⁻¹) ?_))
    exact (key a).symm.trans ((congrArg Subtype.val h).trans (key b))
  · obtain ⟨A, hA⟩ : (v z)⁻¹ * (r : G) * v z ∈ R :=
      R.mul_mem (R.mul_mem (R.inv_mem (hTmem _)) r.2) (hTmem _)
    obtain ⟨a, rfl⟩ := Quotient.exists_rep A
    refine ⟨_, Subtype.ext ((key a).trans ?_)⟩
    rw [show hφ.holonomy z (Path.Homotopic.Quotient.mk a) = _ from hA]
    group

/-- **A cocycle that sees every loop once.** -/
theorem exists_bijective_holonomy {F : Type} [TopologicalSpace F] [PathConnectedSpace F]
    [LocallyPathConnectedSpace F] (hF : SemilocallySimplyConnected F) (z : F) :
    ∃ (Γ : Type) (_ : Group Γ) (χ : F → F → Γ) (hχ : IsLocalCocycle χ),
      Bijective (hχ.holonomy z) := by
  classical
  obtain ⟨φ, hφ, hu⟩ := Path.Homotopic.exists_universal_cocycle (fun x => by
    obtain ⟨N, hN, hNs⟩ := hF x
    exact ⟨N, hN, fun a l hl => hNs l (Path.refl a) (fun t => hl (mem_range_self t))
      fun _ => hl ⟨0, l.source⟩⟩) z
  have hinj : Injective (hφ.holonomy z) := by
    intro A B hAB
    obtain ⟨a, rfl⟩ := Quotient.exists_rep A
    obtain ⟨b, rfl⟩ := Quotient.exists_rep B
    obtain ⟨g, g0, hg, -⟩ := hu a
    obtain ⟨h, h0, hh, huniq⟩ := hu b
    refine Quotient.sound (huniq a g g0 hg ?_)
    have e₁ := hφ.holonomy_eq a g hg
    have e₂ := hφ.holonomy_eq b h hh
    rw [g0, mul_one] at e₁
    rw [h0, mul_one] at e₂
    exact inv_injective (e₁.symm.trans (hAB.trans e₂))
  exact hφ.exists_bijective_of_injective z hinj

end IsLocalCocycle

end
