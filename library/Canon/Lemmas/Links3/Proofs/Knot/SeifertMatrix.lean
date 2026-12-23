import Canon.Bridge.Proofs.GordonLitherland.Homology
import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.Determinant
import Canon.Lemmas.Knot.EmptyLinkSeifert
import Canon.Lemmas.Links3.Proofs.Knot.SeifertSurface
import Canon.Lemmas.Links3.Proofs.KnotPolynomial.ArfInvariant
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SmoothLoop
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Congruence

/-!
# Seifert matrices of period one and of period `2π`

A Seifert matrix of a link is read off a basis of the first homology of an oriented surface bounded
by the link. For `Canon.Link.IsSeifertMatrix` the basis consists of continuously differentiable
loops of period one from a common point, for `Knot.IsSeifertMatrix` of smooth closed curves of
period `2π` anywhere on the surface. The linking number of a loop with the push-off of another one
depends only on their classes, so the matrices are the same, and with them the determinant and the
Arf invariant of the link.

## Main results

In the namespace `Published3.Links`:

* `isSeifertMatrix_iff_onSurface`: the matrices of one surface.
* `isSeifertMatrix_toPeriodOne_iff`: the Seifert matrices of a link.
* `isDeterminant_toPeriodOne_iff`, `isArfInvariant_toPeriodOne_iff`: the invariants read from them.
* `isArfInvariant_zero_of_empty`: the difference for the empty link.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Published3.Links

/-- The linking number of a closed curve `κ` with the image of a closed curve `b` under a map into
the complement of `κ` is a value of the homomorphism given by `κ` on the first homology, at the
class of any element of the fundamental group that represents `b`. -/
private theorem linkingWith_eq_of_representsLoop {X : Type*} [TopologicalSpace X]
    {κ : ℝ → EuclideanSpace ℝ (Fin 3)} (hκ : ContDiff ℝ 1 κ) (pκ : Function.Periodic κ 1)
    (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, κ s ≠ f y) {x : X}
    {g : FundamentalGroup X x} {b : C(Circle, X)} (hgb : FundamentalGroup.RepresentsLoop g b)
    (h : Canon.AreDisjointLoops κ fun t => f (b (Circle.exp (2 * Real.pi * t)))) :
    Canon.GaussIntegral.linkingWith hκ pκ f hf x (Canon.abelianizedClass g) =
      Canon.linkingNumber h := by
  obtain ⟨q, hq⟩ := hgb
  rw [← Canon.GaussIntegral.linkingWith_conj hκ pκ f hf q g, hq]
  exact Canon.GaussIntegral.linkingWith_eq_linkingNumber hκ pκ f hf _ (fun t => rfl) h

/-- The linking number of a loop of a Seifert surface with the push-off of another one depends only
on the classes of the loops in the first homology of the surface. -/
private theorem linkingNumber_pushOff_eq {L : Canon.Link} (S : Canon.SeifertSurface L) {ε : ℝ}
    (hε : ∀ p ∈ S.carrier, S.pushOff ε p ∉ S.carrier) {x : S.carrier}
    {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (hγ : ContDiff ℝ 1 γ) (hδ : ContDiff ℝ 1 δ)
    (pγ : Function.Periodic γ 1) (pδ : Function.Periodic δ 1) (mγ : ∀ t, γ t ∈ S.carrier)
    (mδ : ∀ t, δ t ∈ S.carrier) (γ0 : γ 0 = x) (δ0 : δ 0 = x) {a b : C(Circle, S.carrier)}
    (ha : ContDiff ℝ 1 fun t : ℝ => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    (hb : ContDiff ℝ 1 fun t : ℝ => (b (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {g h : FundamentalGroup S.carrier x} (hga : FundamentalGroup.RepresentsLoop g a)
    (hhb : FundamentalGroup.RepresentsLoop h b)
    (eγ : S.loopClass γ hγ.continuous pγ mγ γ0 = Canon.abelianizedClass g)
    (eδ : S.loopClass δ hδ.continuous pδ mδ δ0 = Canon.abelianizedClass h) :
    ∃ D : Canon.AreDisjointLoops γ fun t => S.pushOff ε (δ t),
      Canon.linkingNumber D =
        Knot.curveLinkingNumber (fun t => (a (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
          fun t => S.pushOff ε (b (Circle.exp t)) := by
  have hpush : ∀ {η : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 η → (∀ t, η t ∈ S.carrier) →
      ContDiff ℝ 1 fun t => S.pushOff ε (η t) := fun hη mη =>
    hη.add ((S.contDiff_normal_comp hη mη).const_smul ε)
  have hne : ∀ p ∈ S.carrier, ∀ q ∈ S.carrier, p ≠ S.pushOff ε q := fun p hp q hq e =>
    hε q hq (e ▸ hp)
  have pc : ∀ c : C(Circle, S.carrier), Function.Periodic
      (fun t : ℝ => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := fun c t => by
    simp only [Circle.periodic_exp t]
  have p1 : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, Function.Periodic c (2 * Real.pi) →
      Function.Periodic (fun t => c (2 * Real.pi * t)) 1 := fun hc t => by
    simp only [mul_add, mul_one]
    exact hc _
  have c1 : ∀ {c : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 c →
      ContDiff ℝ 1 fun t => c (2 * Real.pi * t) := fun hc =>
    hc.comp (contDiff_const.mul contDiff_id)
  have hb' := hpush hb fun t => (b (Circle.exp t)).2
  have pb' : Function.Periodic (fun t : ℝ => S.pushOff ε (b (Circle.exp t))) (2 * Real.pi) :=
    fun t => by simp only [Circle.periodic_exp t]
  have D : Canon.AreDisjointLoops γ fun t => S.pushOff ε (δ t) :=
    ⟨hγ, hpush hδ mδ, pγ, fun t => by simp only [pδ t], fun s t => hne _ (mγ s) _ (mδ t)⟩
  have D₁ : Canon.AreDisjointLoops γ fun t => S.pushOff ε (b (Circle.exp (2 * Real.pi * t))) :=
    ⟨hγ, c1 hb', pγ, p1 pb', fun s t => hne _ (mγ s) _ (b _).2⟩
  have D₂ : Canon.AreDisjointLoops
      (fun t => (a (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (b (Circle.exp (2 * Real.pi * t))) :=
    ⟨c1 ha, c1 hb', p1 (pc a), p1 pb', fun s t => hne _ (a _).2 _ (b _).2⟩
  refine ⟨D, ?_⟩
  -- first replace the loop that is pushed off, then the other one
  have h1 : Canon.linkingNumber D = Canon.linkingNumber D₁ := by
    have hf : ∀ (z : S.carrier) s, γ s ≠ S.pushOffMap ε z := fun z s => hne _ (mγ s) _ z.2
    have e : Canon.GaussIntegral.linkingWith hγ pγ _ hf x
        (S.loopClass δ hδ.continuous pδ mδ δ0) = Canon.linkingNumber D :=
      Canon.GaussIntegral.linkingWith_eq_linkingNumber hγ pγ _ hf _ (fun t => rfl) D
    exact e.symm.trans ((congrArg _ eδ).trans
      (linkingWith_eq_of_representsLoop hγ pγ (S.pushOffMap ε) hf hhb D₁))
  have h2 : Canon.linkingNumber D₁ = Canon.linkingNumber D₂ := by
    have hf : ∀ (z : S.carrier) (s : ℝ),
        S.pushOff ε (b (Circle.exp (2 * Real.pi * s))) ≠ S.inclusion z :=
      fun z s => (hne _ z.2 _ (b _).2).symm
    have e : Canon.GaussIntegral.linkingWith (c1 hb') (p1 pb') _ hf x
        (S.loopClass γ hγ.continuous pγ mγ γ0) = Canon.linkingNumber D₁.symm :=
      Canon.GaussIntegral.linkingWith_eq_linkingNumber _ _ _ hf _ (fun t => rfl) D₁.symm
    rw [← Canon.linkingNumber_comm D₁, ← Canon.linkingNumber_comm D₂]
    exact e.symm.trans ((congrArg _ eγ).trans
      (linkingWith_eq_of_representsLoop (c1 hb') (p1 pb') S.inclusion hf hga D₂.symm))
  rw [h1, h2]
  exact Knot.linkingNumber_comp_two_pi ha hb' (pc a) pb' (fun s t => hne _ (a _).2 _ (b _).2) D₂

variable {n : ℕ} {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {r : ℕ}

/-- A matrix is a Seifert matrix of one oriented surface with loops of period one exactly when it is
a matrix of the Seifert form of the surface with curves of period `2π`. -/
theorem isSeifertMatrix_iff_onSurface (S : Canon.SeifertSurface k.toPeriodOne)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hν : Knot.IsSeifertMatrix.IsOrientedSurface k S.carrier ν) (hS : EqOn ν S.normal S.carrier)
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.IsSeifertMatrix A ↔ Knot.IsSeifertMatrix.OnSurface S.carrier ν A := by
  have hpush : ∀ (ε : ℝ) (c : C(Circle, S.carrier)),
      Knot.IsSeifertMatrix.pushOff ν ε (fun t => (c (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        fun t => S.pushOff ε (c (Circle.exp t)) := fun ε c => funext fun t => by
    rw [Knot.IsSeifertMatrix.pushOff, hS (c (Circle.exp t)).2, Canon.SeifertSurface.pushOff]
  constructor
  · rintro ⟨x, γ, hc, hp, hm, h0, hb, hA⟩
    choose g hg using fun i => QuotientGroup.mk_surjective
      (Additive.toMul (S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)))
    choose a ha hga using fun i => Knot.exists_contDiff_representsLoop hν.2.1 hν.2.2.1 (g i)
    let comb : (Fin r → ℤ) →+ Canon.AbelianizedFundamentalGroup S.carrier x :=
      { toFun := fun c => ∑ i, c i • S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
    refine ⟨x, a, .ofEquivFun (AddEquiv.ofBijective comb hb).symm.toIntLinearEquiv, ha,
      fun i => ⟨g i, hga i, ?_⟩, ?_⟩
    · rw [Module.Basis.coe_ofEquivFun]
      have e : comb (Pi.single i 1) =
          S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i) := by
        simp [comb, Pi.single_apply]
      exact e.trans (congrArg Additive.ofMul (hg i)).symm
    · filter_upwards [S.eventually_pushOff_notMem,
        eventually_all.2 fun i => eventually_all.2 (hA i)] with ε hε hAε i j
      obtain ⟨D, hD⟩ := hAε i j
      obtain ⟨D', hD'⟩ := linkingNumber_pushOff_eq S hε (hc i) (hc j) (hp i) (hp j) (hm i) (hm j)
        (h0 i) (h0 j) ((ha i).of_le (by simp)) ((ha j).of_le (by simp)) (hga i) (hga j)
        (congrArg Additive.ofMul (hg i)).symm (congrArg Additive.ofMul (hg j)).symm
      rw [← hD, hpush]
      exact hD'
  · rintro ⟨x, a, b, ha, hrep, hA⟩
    choose g hga hbg using hrep
    choose γ hc hp hm h0 hγ using fun i => S.exists_contDiff_loopClass (b i)
    refine ⟨x, γ, hc, hp, hm, h0, ?_, fun i j => ?_⟩
    · simp only [hγ]
      exact (funext fun c => (b.equivFun_symm_apply c).symm :
        (fun c : Fin r → ℤ => ∑ i, c i • b i) = b.equivFun.symm) ▸ b.equivFun.symm.bijective
    · filter_upwards [S.eventually_pushOff_notMem, hA] with ε hε hAε
      rw [hAε i j, hpush]
      exact linkingNumber_pushOff_eq S hε (hc i) (hc j) (hp i) (hp j) (hm i) (hm j) (h0 i) (h0 j)
        ((ha i).of_le (by simp)) ((ha j).of_le (by simp)) (hga i) (hga j) ((hγ i).trans (hbg i))
        ((hγ j).trans (hbg j))

/-- **Seifert matrices.** The Seifert matrices of the period-one form of a link are the Seifert
matrices of the link, if the link has a component. The empty link has none with period one. -/
theorem isSeifertMatrix_toPeriodOne_iff {A : Matrix (Fin r) (Fin r) ℤ} :
    k.toPeriodOne.IsSeifertMatrix A ↔ 0 < n ∧ Knot.IsSeifertMatrix k A := by
  constructor
  · rintro ⟨S, hA⟩
    obtain ⟨ν, hν, hS⟩ := exists_isOrientedSurface_eqOn_normal S
    exact ⟨S.numComponents_pos, _, ν, hν, (isSeifertMatrix_iff_onSurface S hν hS A).1 hA⟩
  · rintro ⟨hn, F, ν, hν, hA⟩
    obtain ⟨S, rfl, rfl⟩ := exists_seifertSurface_of_isOrientedSurface hn hν
    exact ⟨S, (isSeifertMatrix_iff_onSurface S hν (eqOn_refl _ _) A).2 hA⟩

/-- **The determinant of a link.** The number read from the Seifert matrices of the period-one form
of a link is the determinant of the link, if the link has a component. -/
theorem isDeterminant_toPeriodOne_iff {d : ℕ} :
    k.toPeriodOne.IsDeterminant d ↔ 0 < n ∧ Knot.IsDeterminant k d := by
  simp only [Canon.Link.IsDeterminant, Knot.IsDeterminant, isSeifertMatrix_toPeriodOne_iff,
    and_assoc, exists_and_left]
  rfl

/-- **The Arf invariant of a link.** The element `a` of `ZMod 2` is the Arf invariant of the
period-one form of a link exactly when the link has a component and `a` is its Arf invariant. -/
theorem isArfInvariant_toPeriodOne_iff {a : ZMod 2} :
    k.toPeriodOne.IsArfInvariant a ↔ 0 < n ∧ Knot.IsArfInvariant k a := by
  simp only [Canon.Link.IsArfInvariant, Knot.IsArfInvariant, ArfInvariant.isArfOfForm_iff,
    isSeifertMatrix_toPeriodOne_iff, and_assoc, exists_and_left]
  rfl

/-- The empty link has the Arf invariant `0` in the one sense and none in the other. -/
theorem isArfInvariant_zero_of_empty (k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 0) :
    Knot.IsArfInvariant k 0 ∧ ∀ a, ¬k.toPeriodOne.IsArfInvariant a := by
  refine ⟨⟨0, 0, Knot.isSeifertMatrix_of_empty k 0, (ArfInvariant.isArfOfForm_iff _ 0).1 ?_⟩,
    fun a h => (isArfInvariant_toPeriodOne_iff.1 h).1.ne rfl⟩
  have h0 (q : QuadraticForm (ZMod 2) (Fin 0 → ZMod 2)) x : q x = 0 := by
    rw [Subsingleton.elim x 0, QuadraticMap.map_zero]
  simp [Canon.IsArfOfForm, h0]

end Published3.Links
