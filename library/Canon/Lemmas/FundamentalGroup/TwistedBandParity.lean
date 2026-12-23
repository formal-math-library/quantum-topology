/-
The parity of the fibre in the circle bundle over the Möbius band.
-/
import Canon.Lemmas.Covering.Classification
import Canon.Lemmas.Covering.TwoSheets
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.CircleFreeLoop
import Canon.Lemmas.Topology.InvolutionCover

/-!
# The fibre of a twisted band modulo two

The quotient of `S¹ × [-1, 1] × S¹` by `(σ, t, v) ↦ (-σ, -t, J v)`, with `J` the identity or the
inversion, is covered twice by itself, by squaring the last coordinate.  So its fundamental group
has a homomorphism to the group of two elements which is non-trivial on the fibre.

## Main result

* `FundamentalGroup.exists_parity_of_twisted_band`.
-/

open Set Function Topology
open Path.Homotopic.Quotient (mk)

noncomputable section

namespace FundamentalGroup

/-- In the quotient of `S¹ × [-1, 1] × S¹` by `(σ, t, v) ↦ (-σ, -t, J v)` a loop running once
along a fibre is odd for some homomorphism to the group of two elements. -/
theorem exists_parity_of_twisted_band {M : Type*} [TopologicalSpace M] [T2Space M]
    {P : (Circle × ℝ) × Circle → M} (hP : Continuous P) {J : Circle → Circle}
    (hJ : J = id ∨ J = fun v => v⁻¹)
    (hflip : ∀ σ t v, P ((-σ, -t), J v) = P ((σ, t), v))
    (hker : ∀ x y : (Circle × ℝ) × Circle, |x.1.2| ≤ 1 → |y.1.2| ≤ 1 → P x = P y →
      y = x ∨ y = ((-x.1.1, -x.1.2), J x.2))
    {b : Circle × ℝ} (hb : |b.2| ≤ 1) (ℓ : C(Circle, P '' {x | |x.1.2| ≤ 1}))
    (hinj : Injective ℓ) (hfib : ∀ u, ∃ v, (ℓ u).1 = P (b, v)) :
    ∃ χ : FundamentalGroup (P '' {x | |x.1.2| ≤ 1}) (ℓ 1) →* Multiplicative (ZMod 2),
      χ (map ℓ 1 (circleClass (ContinuousMap.id Circle))) ≠ 1 := by
  revert ℓ
  set K : Set ((Circle × ℝ) × Circle) := {x | |x.1.2| ≤ 1} with hKd
  intro ℓ hinj hfib
  have hK : IsCompact K := by
    have : K = (univ ×ˢ Icc (-1) 1) ×ˢ univ := by
      ext x
      simp [K, abs_le]
    rw [this]
    exact (isCompact_univ.prod isCompact_Icc).prod isCompact_univ
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : CompactSpace (P '' K) := isCompact_iff_compactSpace.1 (hK.image hP)
  have hneg : ∀ σ : Circle, -σ ≠ σ := fun σ h => by
    have h' := congrArg ((↑) : Circle → ℂ) h
    exact Circle.coe_ne_zero σ (neg_eq_self.1 (by simpa using h'))
  have hJn : ∀ v, J (-v) = -J v := by rcases hJ with rfl | rfl <;> simp [inv_neg]
  have hJs : ∀ v, J (v * v) = J v * J v := by rcases hJ with rfl | rfl <;> simp
  have hJJ : ∀ v, J (J v) = v := by rcases hJ with rfl | rfl <;> simp
  -- the quotient map and squaring
  let π : K → P '' K := fun x => ⟨P x, mem_image_of_mem P x.2⟩
  have hπc : Continuous π := (hP.comp continuous_subtype_val).subtype_mk _
  have hπs : Surjective π := fun y => by
    obtain ⟨x, hx, he⟩ := y.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  have hπq : IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπs
  have hπk : ∀ x y : K, π x = π y →
      y.1 = x.1 ∨ y.1 = ((-x.1.1.1, -x.1.1.2), J x.1.2) :=
    fun x y h => hker _ _ x.2 y.2 (congrArg Subtype.val h)
  let sm : K → K := fun x => ⟨(x.1.1, x.1.2 * x.1.2), x.2⟩
  let ng : K → K := fun x => ⟨(x.1.1, -x.1.2), x.2⟩
  have hsmc : Continuous sm :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((continuous_snd.comp continuous_subtype_val).mul
        (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  have hngc : Continuous ng :=
    ((continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_snd.comp continuous_subtype_val).neg).subtype_mk _
  choose pre hpre using hπs
  let sq : P '' K → P '' K := fun y => π (sm (pre y))
  let N : P '' K → P '' K := fun y => π (ng (pre y))
  have hsq : ∀ x, sq (π x) = π (sm x) := fun x => by
    refine Subtype.ext ?_
    show P ((sm (pre (π x))).1) = P (sm x).1
    rcases hπk x (pre (π x)) (hpre _).symm with h | h
    · simp only [sm, h]
    · simp only [sm, h, ← hJs, hflip]
  have hN : ∀ x, N (π x) = π (ng x) := fun x => by
    refine Subtype.ext ?_
    show P ((ng (pre (π x))).1) = P (ng x).1
    rcases hπk x (pre (π x)) (hpre _).symm with h | h
    · simp only [ng, h]
    · simp only [ng, h, ← hJn, hflip]
  have hsqc : Continuous sq := hπq.continuous_iff.2 (by
    rw [show sq ∘ π = π ∘ sm from funext hsq]
    exact hπc.comp hsmc)
  have hNc : Continuous N := hπq.continuous_iff.2 (by
    rw [show N ∘ π = π ∘ ng from funext hN]
    exact hπc.comp hngc)
  have hsqrt : ∀ v : Circle, ∃ w, w * w = v := fun v => by
    obtain ⟨s, rfl⟩ := Circle.exp_surjective v
    exact ⟨Circle.exp (s / 2), by rw [← Circle.exp_add]; ring_nf⟩
  have hN0 : ∀ y, N y ≠ y := fun y h => by
    obtain ⟨x, rfl⟩ := hπq.surjective y
    rw [hN] at h
    rcases hπk _ _ h with e | e
    · exact hneg _ (congrArg Prod.snd e).symm
    · exact hneg x.1.1.1 (congrArg (fun z => z.1.1) e).symm
  have hNN : Involutive N := fun y => by
    obtain ⟨x, rfl⟩ := hπq.surjective y
    exact (congrArg N (hN x)).trans ((hN _).trans (Subtype.ext (by simp [π, ng])))
  have hsqker : ∀ y z, sq y = sq z ↔ z = y ∨ z = N y := by
    intro y z
    obtain ⟨x, rfl⟩ := hπq.surjective y
    obtain ⟨x', rfl⟩ := hπq.surjective z
    constructor
    · intro h
      rw [hsq, hsq] at h
      have hsqeq : ∀ a c : Circle, c * c = a * a → c = a ∨ c = -a := fun a c h => by
        rcases mul_self_eq_mul_self_iff.1 (congrArg ((↑) : Circle → ℂ) h) with e | e
        · exact Or.inl (Circle.ext e)
        · exact Or.inr (Circle.ext (by simpa using e))
      rw [hN]
      rcases hπk _ _ h with e | e <;> simp only [sm, Prod.mk.injEq] at e <;>
        obtain ⟨e1, e2⟩ := e
      · rcases hsqeq _ _ e2 with e3 | e3
        · exact Or.inl (Subtype.ext (congrArg P (Prod.ext e1 e3)))
        · exact Or.inr (Subtype.ext (congrArg P (Prod.ext e1 e3)))
      · rw [hJs] at e2
        rcases hsqeq _ _ e2 with e3 | e3
        · refine Or.inl (Subtype.ext ?_)
          show P x'.1 = P x.1
          rw [show x'.1 = ((-x.1.1.1, -x.1.1.2), J x.1.2) from Prod.ext e1 e3, hflip]
        · refine Or.inr (Subtype.ext ?_)
          show P x'.1 = P (ng x).1
          rw [show x'.1 = ((-x.1.1.1, -x.1.1.2), -J x.1.2) from Prod.ext e1 e3, ← hJn, hflip]
    · rintro (h | h)
      · rw [h]
      · rw [h, hN, hsq, hsq]
        exact Subtype.ext (congrArg P (Prod.ext rfl (neg_mul_neg _ _).symm))
  have hsqs : Surjective sq := fun y => by
    obtain ⟨x, rfl⟩ := hπq.surjective y
    obtain ⟨w, hw⟩ := hsqrt x.1.2
    exact ⟨π ⟨(x.1.1, w), x.2⟩, (hsq _).trans (Subtype.ext (congrArg P (Prod.ext rfl hw)))⟩
  have hcov : IsCoveringMap sq := isCoveringMap_of_involution hsqc hsqs hNc hNN hN0 hsqker
  -- the loop in the coordinates of the fibre
  let fb : C(Circle, P '' K) :=
    ⟨fun v => π ⟨(b, v), hb⟩, hπc.comp ((continuous_const.prodMk continuous_id).subtype_mk _)⟩
  have hfb : Injective fb := fun v w h => by
    rcases hπk _ _ h with e | e
    · exact (congrArg Prod.snd e).symm
    · exact absurd (congrArg (fun z => z.1.1) e).symm (hneg _)
  choose v hv using hfib
  have hvc : Continuous v :=
    (fb.continuous.isClosedEmbedding hfb).isEmbedding.continuous_iff.2 (by
      rw [show (fb : Circle → P '' K) ∘ v = ℓ from funext fun u => Subtype.ext (hv u).symm]
      exact ℓ.continuous)
  obtain ⟨g, rfl⟩ : ∃ g : C(Circle, Circle), ℓ = fb.comp g :=
    ⟨⟨v, hvc⟩, ContinuousMap.ext fun u => Subtype.ext (hv u)⟩
  have hgi : Injective g := fun u u' h => hinj (congrArg fb h)
  have hgb : Bijective g :=
    ⟨hgi, Circle.surjective_of_continuous_of_injective g.continuous hgi⟩
  let gh : Circle ≃ₜ Circle :=
    g.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hgb)
  obtain ⟨w, hw⟩ := hsqrt (g 1)
  have hwmem : sq (π ⟨(b, w), hb⟩) = (fb.comp g) 1 :=
    (hsq _).trans (Subtype.ext (congrArg P (Prod.ext rfl hw)))
  let e₀ : sq ⁻¹' {(fb.comp g) 1} := ⟨π ⟨(b, w), hb⟩, hwmem⟩
  have hcard : Nat.card (sq ⁻¹' {(fb.comp g) 1}) = 2 := by
    refine (Nat.card_eq_two_iff' e₀).2 ⟨⟨N e₀.1, ?_⟩, fun h => hN0 _ (congrArg Subtype.val h),
      fun z hz => Subtype.ext ?_⟩
    · show sq (N e₀.1) = _
      rw [← (hsqker _ _).2 (Or.inr rfl)]
      exact e₀.2
    · exact ((hsqker _ _).1 (e₀.2.trans z.2.symm)).resolve_left fun h => hz (Subtype.ext h)
  obtain ⟨χ, hχ⟩ := hcov.exists_monoidHom_zmod_two_monodromy_eq_iff hcard e₀
  refine ⟨χ, fun h0 => ?_⟩
  let l : Path (g 1) (g 1) :=
    { toFun := fun t => g 1 * Circle.exp (2 * Real.pi * t)
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp [Circle.exp_two_pi] }
  have hall : ∀ β : FundamentalGroup Circle 1, χ (map (fb.comp g) 1 β) = 1 := fun β => by
    let gen : FundamentalGroup Circle 1 := circleClass (ContinuousMap.id Circle)
    have hgen : Circle.fundamentalGroupEquiv 1 gen = Multiplicative.ofAdd 1 :=
      Circle.fundamentalGroupEquiv_circleClass_id
    have hpow : β = gen ^ (Circle.fundamentalGroupEquiv 1 β).toAdd := by
      refine (Circle.fundamentalGroupEquiv 1).injective ?_
      rw [map_zpow, hgen, ← ofAdd_zsmul, smul_eq_mul,
        mul_one, ofAdd_toAdd]
    rw [hpow]
    exact ((congrArg χ (map_zpow _ _ _)).trans (map_zpow χ _ _)).trans (by rw [h0, one_zpow])
  obtain ⟨β, hβ⟩ := (map_homeomorph_bijective gh (1 : Circle)).2 (fromPath (mk l))
  have h1 : χ (fromPath (mk (l.map fb.continuous))) = 1 := by
    have h := hall β
    rw [map_comp_apply] at h
    rw [show map g 1 β = fromPath (mk l) from hβ] at h
    exact h
  have h2 := congrArg Subtype.val ((hχ _).2 h1)
  let Γ : unitInterval → P '' K := fun t => π ⟨(b, w * Circle.exp (Real.pi * t)), hb⟩
  have hΓ : ∀ t, sq (Γ t) = (l.map fb.continuous) t := fun t => by
    refine (hsq _).trans (Subtype.ext (congrArg P (Prod.ext rfl ?_)))
    show w * Circle.exp (Real.pi * t) * (w * Circle.exp (Real.pi * t)) =
      g 1 * Circle.exp (2 * Real.pi * t)
    rw [mul_mul_mul_comm, hw, ← Circle.exp_add]
    ring_nf
  rw [show (fromPath (mk (l.map fb.continuous))) = mk (l.map fb.continuous) from rfl,
    hcov.monodromy_mk_eq_of_lift _ e₀
      (hπc.comp ((continuous_const.prodMk (continuous_const.mul (Circle.exp.continuous.comp
        (continuous_const.mul continuous_subtype_val)))).subtype_mk _)) hΓ
      (Subtype.ext (congrArg P (Prod.ext rfl (by simp))))] at h2
  have h3 := hfb (a₁ := w * Circle.exp (Real.pi * (1 : unitInterval))) (a₂ := w) h2
  have h4 := congrArg ((↑) : Circle → ℂ) h3
  simp at h4
  exact Circle.coe_ne_zero w (neg_eq_self.1 h4)

end FundamentalGroup
