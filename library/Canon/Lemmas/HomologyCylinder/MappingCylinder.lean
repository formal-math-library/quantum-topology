/-
Mapping cylinders as homology cylinders.
-/
import Canon.Lemmas.HomologyCylinder.Intertwining
import Canon.Lemmas.HomologyCylinder.PinchedCylinder

/-!
# Mapping cylinders

Every orientation preserving homeomorphism of `Σ` fixed on the boundary has a mapping cylinder,
any two of which, and any two for isotopic homeomorphisms, are equivalent; the product of the
mapping cylinders of `φ` and `ψ` is a mapping cylinder of `φ ψ`.

## Main results

* `HomologyCylinder.exists_isMappingCylinder`: existence.
* `HomologyCylinder.IsMappingCylinder.equivalent`: uniqueness up to isotopy.
* `HomologyCylinder.IsProduct.isMappingCylinder`: the product of two mapping cylinders.
-/

open AlgebraicTopology CategoryTheory Set Topology TopManifold
open scoped unitInterval

noncomputable section

namespace HomologyCylinder

variable {g : ℕ} {S : Surface.OneBoundary g}

instance (M : HomologyCylinder S) : CompactSpace M.carrier := M.compactSpace

instance (M : HomologyCylinder S) : T2Space M.carrier := M.isTopologicalManifold.t2Space

/-- Every orientation preserving homeomorphism fixed on the boundary has a mapping cylinder. -/
theorem exists_isMappingCylinder (φ : S.homeoGroup) :
    ∃ M : HomologyCylinder S, IsMappingCylinder φ M :=
  exists_pinchedCylinder φ

/-- **Mapping cylinders of isotopic homeomorphisms are equivalent.** -/
theorem IsMappingCylinder.equivalent {φ φ' : S.homeoGroup} {M M' : HomologyCylinder S}
    (h : IsMappingCylinder φ M) (h' : IsMappingCylinder φ' M')
    (hiso : Homeomorph.IsotopicThrough S.homeoGroup (φ : S.carrier ≃ₜ S.carrier)
      (φ' : S.carrier ≃ₜ S.carrier)) :
    Equivalent M M' := by
  obtain ⟨q, hq, hqe, hqp, hqm⟩ := h
  obtain ⟨q', hq', hqe', hqp', hqm'⟩ := h'
  set ψ : S.carrier ≃ₜ S.carrier := (φ : S.carrier ≃ₜ S.carrier)
  obtain ⟨F, hF0, hF1, hF⟩ := Homeomorph.isotopicThrough_iff.1 hiso
  choose K hK hKF using hF
  let G : S.carrier × I → S.carrier × I := fun p => (F (p.2, ψ.symm p.1), p.2)
  have hG : Continuous G := by fun_prop
  have hGfix : ∀ t, ∀ x ∈ S.boundary, K t (ψ.symm x) = x := fun t x hx => by
    have h1 : ψ.symm x = x := ψ.injective (by rw [ψ.apply_symm_apply]; exact (φ.2.1 x hx).symm)
    rw [h1]
    exact (hK t).1 x hx
  have hGs : Function.Surjective G := fun p =>
    ⟨(ψ ((K p.2).symm p.1), p.2), Prod.ext (by
      show F (p.2, ψ.symm (ψ ((K p.2).symm p.1))) = p.1
      rw [ψ.symm_apply_apply, ← hKF, Homeomorph.apply_symm_apply]) rfl⟩
  have hGe : ∀ a b, q a = q b ↔ q' (G a) = q' (G b) := by
    rintro ⟨x, s⟩ ⟨y, t⟩
    rw [hqe, hqe']
    show _ ↔ F (s, ψ.symm x) = F (t, ψ.symm y) ∧ (s = t ∨ F (s, ψ.symm x) ∈ S.boundary)
    simp only [← hKF]
    have hb : ∀ t z, K t (ψ.symm z) ∈ S.boundary ↔ z ∈ S.boundary := fun t z => by
      rw [apply_mem_boundary_iff (hK t).1, show ψ.symm z ∈ S.boundary ↔ ψ (ψ.symm z) ∈ S.boundary
        from (apply_mem_boundary_iff φ.2.1).symm, ψ.apply_symm_apply]
    constructor
    · rintro ⟨rfl, rfl | hx⟩
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨by rw [hGfix s x hx, hGfix t x hx], Or.inr ((hb s x).2 hx)⟩
    · rintro ⟨heq, rfl | hx⟩
      · exact ⟨ψ.symm.injective ((K s).injective heq), Or.inl rfl⟩
      · have hx' := (hb s x).1 hx
        have hy' := (hb t y).1 (heq ▸ hx)
        rw [hGfix s x hx', hGfix t y hy'] at heq
        exact ⟨heq, Or.inr hx'⟩
  obtain ⟨e, he⟩ := exists_homeomorph_of_eq_iff q.continuous (q'.continuous.comp hG) hq
    (hq'.comp hGs) hGe
  refine equivalent_of_homeomorph e (fun x => ?_) fun x => ?_
  · rw [hqp, he, hqp']
    show q' (F (1, ψ.symm (ψ x)), 1) = _
    rw [ψ.symm_apply_apply, hF1]
  · rw [hqm, he, hqm']
    show q' (F (0, ψ.symm x), 0) = _
    rw [hF0, ψ.apply_symm_apply]

/-- **The product of two mapping cylinders is the mapping cylinder of the composite.** -/
theorem IsProduct.isMappingCylinder {φ ψ : S.homeoGroup} {M N P : HomologyCylinder S}
    (h : IsProduct N M P) (hM : IsMappingCylinder φ M) (hN : IsMappingCylinder ψ N) :
    IsMappingCylinder (φ * ψ) P := by
  obtain ⟨jM, jN, hjM, hjN, hun, hglue, hmeet, hPm, hPp⟩ := h
  obtain ⟨qM, hqM, hqMe, hqMp, hqMm⟩ := hM
  obtain ⟨qN, hqN, hqNe, hqNp, hqNm⟩ := hN
  set f : S.carrier ≃ₜ S.carrier := (φ : S.carrier ≃ₜ S.carrier) with hf
  have hfb : ∀ {x}, f.symm x ∈ S.boundary ↔ x ∈ S.boundary := fun {x} => by
    rw [← apply_mem_boundary_iff φ.2.1 (x := f.symm x), f.apply_symm_apply]
  let lo : C(S.carrier × I, P.carrier) :=
    jM.comp (qM.comp ⟨fun p => (p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ))),
      continuous_fst.prodMk (continuous_projIcc.comp (by fun_prop))⟩)
  let hi : C(S.carrier × I, P.carrier) :=
    jN.comp (qN.comp ⟨fun p => (f.symm p.1, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)),
      (f.symm.continuous.comp continuous_fst).prodMk (continuous_projIcc.comp (by fun_prop))⟩)
  have hmid : ∀ x, jM (qM (x, 1)) = jN (qN (f.symm x, 0)) := fun x => by
    rw [← hqNm, ← hglue, hqMp]
    rw [f.apply_symm_apply]
  have hjoin : ∀ p : S.carrier × I, (p.2 : ℝ) = 1 / 2 → lo p = hi p := fun p hp => by
    show jM (qM (_, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ)))) =
      jN (qN (_, projIcc 0 1 zero_le_one (2 * (p.2 : ℝ) - 1)))
    rw [hp, show (2 : ℝ) * (1 / 2) = 1 by norm_num, sub_self, projIcc_right, projIcc_left]
    exact hmid _
  let qP : C(S.carrier × I, P.carrier) :=
    ⟨fun p => if (p.2 : ℝ) ≤ 1 / 2 then lo p else hi p,
      continuous_if_le (continuous_subtype_val.comp continuous_snd) continuous_const
        lo.continuous.continuousOn hi.continuous.continuousOn hjoin⟩
  have hPlo : ∀ x (s : I), (s : ℝ) ≤ 1 / 2 →
      qP (x, s) = jM (qM (x, projIcc 0 1 zero_le_one (2 * (s : ℝ)))) := fun x s hs => if_pos hs
  have hPhi : ∀ x (s : I), 1 / 2 ≤ (s : ℝ) →
      qP (x, s) = jN (qN (f.symm x, projIcc 0 1 zero_le_one (2 * (s : ℝ) - 1))) := fun x s hs => by
    rcases hs.lt_or_eq with h | h
    · exact if_neg (not_le.2 h)
    · exact (if_pos h.ge).trans (hjoin (x, s) h.symm)
  refine ⟨qP, fun z => ?_, fun x y s t => ⟨fun he => ?_, fun he => ?_⟩, fun x => ?_, fun x => ?_⟩
  · rcases (hun.symm ▸ mem_univ z : z ∈ range jM ∪ range jN) with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · obtain ⟨⟨x, s⟩, rfl⟩ := hqM a
      refine ⟨(x, ⟨(s : ℝ) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩), ?_⟩
      rw [hPlo _ _ (by show (s : ℝ) / 2 ≤ 1 / 2; linarith [s.2.2])]
      show jM (qM (x, projIcc 0 1 zero_le_one (2 * ((s : ℝ) / 2)))) = _
      rw [mul_div_cancel₀ _ two_ne_zero, projIcc_val]
    · obtain ⟨⟨x, s⟩, rfl⟩ := hqN b
      refine ⟨(f x, ⟨((s : ℝ) + 1) / 2, by linarith [s.2.1], by linarith [s.2.2]⟩), ?_⟩
      rw [hPhi _ _ (by show 1 / 2 ≤ ((s : ℝ) + 1) / 2; linarith [s.2.1]), f.symm_apply_apply]
      show jN (qN (x, projIcc 0 1 zero_le_one (2 * (((s : ℝ) + 1) / 2) - 1))) = _
      rw [mul_div_cancel₀ _ two_ne_zero, add_sub_cancel_right, projIcc_val]
  · have hlow : ∀ u v : I, (u : ℝ) ≤ 1 / 2 → (v : ℝ) ≤ 1 / 2 →
        projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ)) = projIcc 0 1 zero_le_one (2 * (v : ℝ)) →
        u = v := fun u v hu hv h => by
      rw [projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith⟩,
        projIcc_of_mem _ ⟨by linarith [v.2.1], by linarith⟩] at h
      have h' : 2 * (u : ℝ) = 2 * (v : ℝ) := congrArg Subtype.val h
      exact Subtype.ext (by linarith)
    have hupp : ∀ u v : I, 1 / 2 ≤ (u : ℝ) → 1 / 2 ≤ (v : ℝ) →
        projIcc (0 : ℝ) 1 zero_le_one (2 * (u : ℝ) - 1) =
          projIcc 0 1 zero_le_one (2 * (v : ℝ) - 1) →
        u = v := fun u v hu hv h => by
      rw [projIcc_of_mem _ ⟨by linarith, by linarith [u.2.2]⟩,
        projIcc_of_mem _ ⟨by linarith, by linarith [v.2.2]⟩] at h
      have h' : 2 * (u : ℝ) - 1 = 2 * (v : ℝ) - 1 := congrArg Subtype.val h
      exact Subtype.ext (by linarith)
    have hmix : ∀ a b (u v : I), (u : ℝ) ≤ 1 / 2 → 1 / 2 ≤ (v : ℝ) → qP (a, u) = qP (b, v) →
        a = b ∧ (u = v ∨ a ∈ S.boundary) := by
      intro a b u v hu hv he
      rw [hPlo _ _ hu, hPhi _ _ hv] at he
      obtain ⟨w, hw₁, hw₂⟩ := hmeet _ _ he
      rw [hqMp, hqMe] at hw₁
      rw [hqNm, hqNe] at hw₂
      obtain ⟨rfl, h₁⟩ := hw₁
      obtain ⟨hb, h₂⟩ := hw₂
      refine ⟨by rw [← hb, f.apply_symm_apply], ?_⟩
      rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · rw [projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith⟩] at h₁
          rw [projIcc_of_mem _ ⟨by linarith, by linarith [v.2.2]⟩] at h₂
          have e₁ : 2 * (u : ℝ) = 1 := congrArg Subtype.val h₁
          have e₂ : 2 * (v : ℝ) - 1 = 0 := congrArg Subtype.val h₂
          exact Or.inl (Subtype.ext (by linarith))
        · exact Or.inr ((apply_mem_boundary_iff φ.2.1).2 (hb ▸ h₂))
      · exact Or.inr h₁
    rcases le_total (s : ℝ) (1 / 2) with hs | hs <;> rcases le_total (t : ℝ) (1 / 2) with ht | ht
    · rw [hPlo _ _ hs, hPlo _ _ ht] at he
      obtain ⟨rfl, h⟩ := (hqMe _ _ _ _).1 (hjM.injective he)
      exact ⟨rfl, h.imp (hlow s t hs ht) id⟩
    · exact hmix x y s t hs ht he
    · obtain ⟨rfl, h⟩ := hmix y x t s ht hs he.symm
      exact ⟨rfl, h.imp Eq.symm id⟩
    · rw [hPhi _ _ hs, hPhi _ _ ht] at he
      obtain ⟨h₁, h⟩ := (hqNe _ _ _ _).1 (hjN.injective he)
      exact ⟨f.symm.injective h₁, h.imp (hupp s t hs ht) hfb.1⟩
  · obtain ⟨rfl, rfl | hx⟩ := he
    · rfl
    · have hc : ∀ u : I, qP (x, u) = jM (qM (x, 1)) := fun u => by
        rcases le_total (u : ℝ) (1 / 2) with hu | hu
        · rw [hPlo _ _ hu]
          exact congrArg jM ((hqMe _ _ _ _).2 ⟨rfl, Or.inr hx⟩)
        · rw [hPhi _ _ hu, hmid]
          exact congrArg jN ((hqNe _ _ _ _).2 ⟨rfl, Or.inr (hfb.2 hx)⟩)
      rw [hc s, hc t]
  · rw [hPp, hqNp, hPhi _ _ (by norm_num)]
    show _ = jN (qN (f.symm (f ((ψ : S.carrier ≃ₜ S.carrier) x)),
      projIcc 0 1 zero_le_one (2 * ((1 : I) : ℝ) - 1)))
    rw [f.symm_apply_apply, show 2 * ((1 : I) : ℝ) - 1 = 1 by norm_num, projIcc_right]
    rfl
  · rw [hPm, hqMm, hPlo _ _ (by norm_num), show 2 * ((0 : I) : ℝ) = 0 by norm_num, projIcc_left]
    rfl

end HomologyCylinder
