import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Isotopy.JoinedInvariance
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Nested.Joined
import Canon.Lemmas.FurtherProofs.SeidelSmith.Braids.Passes

/-!
# Symplectic Khovanov cohomology does not depend on the data

The straight motion of the points of one choice of data to those of another one carries loops for a
braid to loops for the same braid, and the Lagrangian submanifolds are joined over it.

## Main results

* `SeidelSmith.homotopic_of_isBraidLoop_of_ordered`
* `SeidelSmith.isJoinedTo_of_data`, `SeidelSmith.nonempty_cohomology_equiv_of_data`
-/

open Set Function EmbeddedKahler SymplecticKhovanov Braid FurtherProofs.SeidelSmith
open FurtherTheory.SymplecticKhovanov
open scoped ContDiff

namespace SeidelSmith

open CategoryTheory in
/-- Loops for one braid at different increasing points are conjugate by each motion that keeps the
order of the points. -/
theorem homotopic_of_isBraidLoop_of_ordered {m : ℕ} {t t' : Fin m → ℝ} (ht : StrictMono t)
    (ht' : StrictMono t') {β : BraidGroup m} {γ γ' c : ℝ → Fin m → ℂ} (h : IsBraidLoop t β γ)
    (h' : IsBraidLoop t' β γ') {x x' : UnorderedConfigurationSpace (Fin m) ℂ} {p : Path x x}
    {p' : Path x' x'} {q : Path x x'} (hp : HasTrace γ p) (hp' : HasTrace γ' p')
    (hq : HasTrace c q) (hc : Continuous c) (h0 : c 0 = fun k => (t k : ℂ))
    (h1 : c 1 = fun k => (t' k : ℂ)) (hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono fun k => (c r k).re) :
    (p.trans q).Homotopic (q.trans p') := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  let S : Set (Fin m → ℂ) := {z | StrictMono fun k => (z k).re}
  have hS : Convex ℝ S := fun z hz w hw r s hr hs hrs k l hkl => by
    have h1 := convex_Ioi (0 : ℝ) (sub_pos.2 (hz hkl)) (sub_pos.2 (hw hkl)) hr hs hrs
    simp only [smul_eq_mul, mem_Ioi] at h1
    simp only [Pi.add_apply, Pi.smul_apply, Complex.add_re, Complex.real_smul,
      Complex.re_ofReal_mul]
    linarith
  have := hS.contractibleSpace ⟨c 0, hm 0 h01⟩
  have hν : ∀ {t : Fin m → ℝ}, StrictMono t → ∀ s ∈ Icc (0 : ℝ) 1,
      (fun k => (1 - (s : ℂ)) * t k + (s : ℂ) * (k.val + 1)) ∈ S := fun {t} ht s hs => by
    have h2 : (fun k => (t k : ℂ)) ∈ S := fun i j hij => by simpa using ht hij
    have h3 : (fun k : Fin m => (k.val + 1 : ℂ)) ∈ S := fun i j hij => by simpa using hij
    have h4 := hS h2 h3 (sub_nonneg.2 hs.2) hs.1 (sub_add_cancel 1 s)
    convert h4 using 2 with k
    simp [mul_add]
  obtain ⟨seg, hs⟩ := exists_segment ht (a := x) (by simpa [h0] using hq 0)
  obtain ⟨seg', hs'⟩ := exists_segment ht' (a := x') (by simpa [h1] using hq 1)
  have hK : (q.trans seg').Homotopic seg := homotopic_of_contractibleSpace (S := S)
    (fun w hw k l hkl => hw.injective (congrArg Complex.re hkl)) (hasTrace_joinMotion hq hs') hs
    (continuousOn_joinMotion hc.continuousOn (by fun_prop) (by simp [h1])) (by fun_prop)
    (joinMotion_mem hm (hν ht')) (hν ht) (by simp [joinMotion, h0]) (by norm_num [joinMotion])
  obtain ⟨g, rfl⟩ := BraidGroup.mk_surjective m β
  rw [← FreeGroup.mk_toWord (x := g)] at h h'
  let P : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk p
  let P' : FundamentalGroupoid.mk x' ⟶ FundamentalGroupoid.mk x' := Path.Homotopic.Quotient.mk p'
  let Q : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk x' := Path.Homotopic.Quotient.mk q
  let T : FundamentalGroupoid.mk x ⟶ FundamentalGroupoid.mk (planeBase m) :=
    Path.Homotopic.Quotient.mk seg
  let T' : FundamentalGroupoid.mk x' ⟶ FundamentalGroupoid.mk (planeBase m) :=
    Path.Homotopic.Quotient.mk seg'
  have H : Groupoid.inv T ≫ P ≫ T = Groupoid.inv T' ≫ P' ≫ T' :=
    Path.Homotopic.Quotient.eq.2 (((isBraidLoop_iff h.1 hp hs _).1 h).trans
      ((isBraidLoop_iff h'.1 hp' hs' _).1 h').symm)
  have hQ : Q ≫ T' = T := Path.Homotopic.Quotient.eq.2 hK
  have hQ' : Q = T ≫ Groupoid.inv T' := by simp [← hQ]
  have key : P ≫ Q = Q ≫ P' := by
    have h3 := congrArg (fun f => T ≫ f ≫ Groupoid.inv T') H
    simpa [hQ'] using h3
  exact Path.Homotopic.Quotient.eq.1 key

/-- Any two data for one braid are joined. -/
theorem isJoinedTo_of_data {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n} (D D' : InvariantData n β) :
    IsJoinedTo D D' := by
  let t : ℝ → Fin (2 * n) → ℝ := fun r k => (1 - r) * D.points k + r * D'.points k
  have ht : ContDiff ℝ ∞ t := by fun_prop
  have hm : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono (t r) := fun r hr i j hij => by
    have h1 := convex_Ioi (0 : ℝ) (sub_pos.2 (D.strictMono hij)) (sub_pos.2 (D'.strictMono hij))
      (sub_nonneg.2 hr.2) hr.1 (sub_add_cancel 1 r)
    simp only [smul_eq_mul, mem_Ioi] at h1
    simp only [t]
    linarith
  have e0 : t 0 = D.points := funext fun k => by simp [t]
  have e1 : t 1 = D'.points := funext fun k => by simp [t]
  obtain ⟨m, hL⟩ := exists_areJoined_of_isNested hn ht hm (e0.symm ▸ D.isNestedMatchingLagrangian)
    (e1.symm ▸ D'.isNestedMatchingLagrangian) D.isGrading D'.isGrading
  have hc : ContDiff ℝ ∞ fun (r : ℝ) k => (t r k : ℂ) :=
    contDiff_pi.2 fun k => Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 ht k)
  have hi : ∀ r ∈ Icc (0 : ℝ) 1, Injective fun k => (t r k : ℂ) := fun r hr =>
    Complex.ofReal_injective.comp (hm r hr).injective
  have hx := isConfigurationOf_real D.strictMono
  have hx' := isConfigurationOf_real D'.strictMono
  obtain ⟨p, hp⟩ := exists_hasTrace_loop D.isBraidLoop.1 hx
  obtain ⟨p', hp'⟩ := exists_hasTrace_loop D'.isBraidLoop.1 hx'
  obtain ⟨q, hq⟩ := exists_hasTrace hc.continuous hi (by rw [e0]; exact hx)
    (by rw [e1]; exact hx')
  exact isJoinedTo_of_homotopic hn hc hp hp' hq
    (homotopic_of_isBraidLoop_of_ordered D.strictMono D'.strictMono D.isBraidLoop D'.isBraidLoop hp
      hp' hq hc.continuous (by rw [e0]) (by rw [e1]) fun r hr => by simpa using hm r hr) hL

/-- **The Floer cohomology of the data of a braid does not depend on the data.** -/
theorem nonempty_cohomology_equiv_of_data {n : ℕ} (hn : 1 ≤ n) {β : BraidGroup n}
    (D D' : InvariantData n β) (k : ℤ) :
    Nonempty (D.floer.cohomology k ≃ₗ[ZMod 2] D'.floer.cohomology k) :=
  (isJoinedTo_of_data hn D D').nonempty_cohomology_equiv hn k

end SeidelSmith
