import Canon.Bridge.Proofs.Surgery.Linking
import Canon.Knot.Determinant
import Canon.Lemmas.Links2.Proofs.Seifert.Surface
import Canon.Lemmas.StandardForms.Blanchfield.SurfaceLoop
import Canon.Other.Proofs.Lemmas.Knot.Seifert.SmoothLoop
import Canon.Other.Proofs.Lemmas.KnotPolynomial.SeifertPairing.Congruence

/-!
# Seifert matrices and determinants of links

`Canon.Link.IsSeifertMatrix` reads a Seifert matrix off continuously differentiable loops through
one point of a surface, the official `Knot.IsSeifertMatrix` off smooth closed curves that need not
meet.  The linking numbers depend on the homology classes of the curves alone, and each class
contains curves of both kinds, so both notions give the same matrices, and the same determinant.

## Main results

* `Published2.Links.Seifert.isSeifertMatrix_iff_onSurface`: the matrices of one surface agree.
* `Published2.Links.Seifert.isSeifertMatrix_iff`, `isSeifertMatrix_toPeriodOne_iff`: the Seifert
  matrices of a link agree.
* `Published2.Links.Seifert.isDeterminant_iff`, `isDeterminant_toPeriodOne_iff`: the determinants of
  a link agree.
-/

open Set Filter Knot Knot.Link FundamentalGroup Canon.GaussIntegral
open Canon (AreDisjointLoops abelianizedClass linkingNumber)
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.Seifert

/-- Linking with a closed curve, read on the class of a free loop. -/
theorem linkingWith_eq_of_representsLoop {X : Type*} [TopologicalSpace X]
    {K : ℝ → EuclideanSpace ℝ (Fin 3)} (hK : ContDiff ℝ 1 K) (hKp : Function.Periodic K 1)
    (f : C(X, EuclideanSpace ℝ (Fin 3))) (hf : ∀ y s, K s ≠ f y) {x : X}
    {g : FundamentalGroup X x} {c : C(Circle, X)} (hg : RepresentsLoop g c)
    (h : AreDisjointLoops K fun t => f (c (Circle.exp (2 * Real.pi * t)))) :
    linkingWith hK hKp f hf x (abelianizedClass g) = linkingNumber h := by
  obtain ⟨q, hq⟩ := hg
  rw [← linkingWith_conj hK hKp f hf q, hq]
  exact linkingWith_eq_linkingNumber hK hKp f hf (circleLoop c) (fun _ => rfl) h

variable {L : Canon.Link} (S : Canon.SeifertSurface L)

/-- The linking number of a loop of a Seifert surface with the push-off of another one depends only
on the classes of the loops in the first homology of the surface. -/
theorem linkingNumber_pushOff_eq {x : S.carrier} {γ γ' : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : Continuous γ) (hp : Function.Periodic γ 1) (hm : ∀ t, γ t ∈ S.carrier) (h0 : γ 0 = x)
    (hc' : Continuous γ') (hp' : Function.Periodic γ' 1) (hm' : ∀ t, γ' t ∈ S.carrier)
    (h0' : γ' 0 = x) {a a' : C(Circle, S.carrier)} {g g' : FundamentalGroup S.carrier x}
    (hg : RepresentsLoop g a) (hg' : RepresentsLoop g' a')
    (hγ : S.loopClass γ hc hp hm h0 = abelianizedClass g)
    (hγ' : S.loopClass γ' hc' hp' hm' h0' = abelianizedClass g') {ε : ℝ}
    (hε : ∀ p ∈ S.carrier, S.pushOff ε p ∉ S.carrier)
    (h : AreDisjointLoops γ fun t => S.pushOff ε (γ' t))
    (h' : AreDisjointLoops (fun t => (a (Circle.exp (2 * Real.pi * t)) : EuclideanSpace ℝ (Fin 3)))
      fun t => S.pushOff ε (a' (Circle.exp (2 * Real.pi * t)))) :
    linkingNumber h = linkingNumber h' := by
  have hne : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ S.carrier → q ∈ S.carrier →
      p ≠ S.pushOff ε q := fun hp hq e => hε _ hq (e ▸ hp)
  -- the push-off may be replaced
  have h₁ : AreDisjointLoops γ fun t => S.pushOff ε (a' (Circle.exp (2 * Real.pi * t))) :=
    ⟨h.contDiff_left, h'.contDiff_right, hp, h'.periodic_right, fun s t => hne (hm s) (a' _).2⟩
  have e₁ : linkingWith h.contDiff_left hp (S.pushOffMap ε) (fun z s => hne (hm s) z.2) x
      (S.loopClass γ' hc' hp' hm' h0') = linkingNumber h :=
    linkingWith_eq_linkingNumber h.contDiff_left hp (S.pushOffMap ε) _ _ (fun _ => rfl) h
  have e₂ := linkingWith_eq_of_representsLoop h.contDiff_left hp (S.pushOffMap ε)
    (fun z s => hne (hm s) z.2) hg' h₁
  -- then the loop on the surface
  have e₃ : linkingWith h'.contDiff_right h'.periodic_right S.inclusion
      (fun z s e => hne z.2 (a' _).2 e.symm) x (S.loopClass γ hc hp hm h0) =
        linkingNumber h₁.symm :=
    linkingWith_eq_linkingNumber h'.contDiff_right h'.periodic_right S.inclusion _ _
      (fun _ => rfl) h₁.symm
  have e₄ := linkingWith_eq_of_representsLoop h'.contDiff_right h'.periodic_right S.inclusion
    (fun z s e => hne z.2 (a' _).2 e.symm) hg h'.symm
  rw [← hγ', e₁] at e₂
  rw [← hγ, e₃, Canon.linkingNumber_comm h₁] at e₄
  exact e₂.trans (e₄.trans (Canon.linkingNumber_comm h'))

variable {n : ℕ} {k : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n}

/-- Loops through one point of a Seifert surface and smooth closed curves of the surface with the
same classes have the same matrix of linking numbers with the push-offs. -/
theorem hasLinkingMatrix_iff_ofCurves (S : Canon.SeifertSurface k.toPeriodOne)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hν : EqOn ν S.normal S.carrier)
    {x : S.carrier} {r : ℕ} {γ : Fin r → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hc : ∀ i, ContDiff ℝ 1 (γ i)) (hp : ∀ i, Function.Periodic (γ i) 1)
    (hm : ∀ i t, γ i t ∈ S.carrier) (h0 : ∀ i, γ i 0 = x) {a : Fin r → C(Circle, S.carrier)}
    (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
    {g : Fin r → FundamentalGroup S.carrier x} (hg : ∀ i, RepresentsLoop (g i) (a i))
    (hγ : ∀ i, S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i) = abelianizedClass (g i))
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.HasLinkingMatrix γ A ↔ IsSeifertMatrix.OfCurves ν
      (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) A := by
  rw [Canon.SeifertSurface.HasLinkingMatrix, IsSeifertMatrix.OfCurves]
  simp only [← eventually_all]
  refine eventually_congr (S.eventually_pushOff_notMem.mono fun ε hε => forall₂_congr fun i j => ?_)
  have hne : ∀ {p q : EuclideanSpace ℝ (Fin 3)}, p ∈ S.carrier → q ∈ S.carrier →
      p ≠ S.pushOff ε q := fun hp hq e => hε _ hq (e ▸ hp)
  have hpush : ∀ {δ : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ 1 δ → (∀ t, δ t ∈ S.carrier) →
      ContDiff ℝ 1 fun t => S.pushOff ε (δ t) := fun hδ hδm =>
    hδ.add ((S.contDiff_normal_comp hδ hδm).const_smul ε)
  have hν' : IsSeifertMatrix.pushOff ν ε
      (fun t => (a j (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) =
        fun t => S.pushOff ε (a j (Circle.exp t)) := funext fun t =>
    congrArg (_ + ε • ·) (hν (a j _).2)
  have hper : ∀ i, Function.Periodic
      (fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) (2 * Real.pi) := fun i t => by
    simp only [Circle.periodic_exp t]
  have hper' : Function.Periodic (fun t : ℝ => S.pushOff ε (a j (Circle.exp t))) (2 * Real.pi) :=
    fun t => by simp only [Circle.periodic_exp t]
  have h : AreDisjointLoops (γ i) fun t => S.pushOff ε (γ j t) :=
    ⟨hc i, hpush (hc j) (hm j), hp i, fun t => by simp only [hp j t],
      fun s t => hne (hm i s) (hm j t)⟩
  have ha' := (ha i).of_le (m := 1) (by simp)
  have hb' := hpush ((ha j).of_le (m := 1) (by simp)) fun t => (a j _).2
  have h' := areDisjointLoops_comp_two_pi ha' hb' (hper i) hper' fun s t => hne (a i _).2 (a j _).2
  have e := linkingNumber_pushOff_eq S (hc i).continuous (hp i) (hm i) (h0 i) (hc j).continuous
    (hp j) (hm j) (h0 j) (hg i) (hg j) (hγ i) (hγ j) hε h h'
  rw [linkingNumber_comp_two_pi ha' hb' (hper i) hper' (fun s t => hne (a i _).2 (a j _).2),
    ← hν'] at e
  rw [← e]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun he => ⟨h, he.symm⟩⟩

/-- **The Seifert matrices of one surface agree.**  For a `Canon.SeifertSurface` of a link and a
smooth field `ν` which extends its normal field and makes its points an official oriented surface,
the matrices in the sense of `Canon.SeifertSurface.IsSeifertMatrix` are the official matrices of the
Seifert form. -/
theorem isSeifertMatrix_iff_onSurface (S : Canon.SeifertSurface k.toPeriodOne)
    {ν : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (h : IsSeifertMatrix.IsOrientedSurface k S.carrier ν) (hν : EqOn ν S.normal S.carrier) {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℤ) :
    S.IsSeifertMatrix A ↔ IsSeifertMatrix.OnSurface S.carrier ν A := by
  constructor
  · rintro ⟨x, γ, hc, hp, hm, h0, hb, hA⟩
    obtain ⟨⟨q, hq⟩, hint, hedge, -⟩ := h
    choose g hg using fun i => (QuotientGroup.mk'_surjective _
      (Additive.toMul (S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i))))
    have hg' : ∀ i, S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i) =
      abelianizedClass (g i) := fun i => (congrArg Additive.ofMul (hg i)).symm
    choose a ha hga using fun i =>
      StandardForms.Blanchfield.exists_smooth_representsLoop_surface k.isClosed_carrier hint hq
        (fun p hp hpk => (hedge p hpk).not_isPlanarAt hpk hp) (g i)
    let comb : (Fin r → ℤ) →+ Canon.AbelianizedFundamentalGroup S.carrier x :=
      { toFun := fun c => ∑ i, c i • S.loopClass (γ i) (hc i).continuous (hp i) (hm i) (h0 i)
        map_zero' := by simp
        map_add' := fun c d => by simp [add_smul, Finset.sum_add_distrib] }
    let e : (Fin r → ℤ) ≃ₗ[ℤ] Canon.AbelianizedFundamentalGroup S.carrier x :=
      (AddEquiv.ofBijective comb hb).toIntLinearEquiv
    refine ⟨x, a, .ofEquivFun e.symm, ha, fun i => ⟨g i, hga i, ?_⟩,
      (hasLinkingMatrix_iff_ofCurves S hν hc hp hm h0 ha hga hg' A).1 hA⟩
    rw [Module.Basis.coe_ofEquivFun]
    refine Eq.trans ?_ (hg' i)
    change ∑ j, (Pi.single i 1 : Fin r → ℤ) j • _ = _
    simp [Pi.single_apply]
  · rintro ⟨x, a, b, ha, hrep, hA⟩
    choose g hg hb using hrep
    choose γ hc hp hm h0 hγ using fun i => S.exists_contDiff_loopClass (b i)
    refine ⟨x, γ, hc, hp, hm, h0, ?_, (hasLinkingMatrix_iff_ofCurves S hν hc hp hm h0 ha hg
      (fun i => (hγ i).trans (hb i)) A).2 hA⟩
    simp only [hγ]
    have e : (fun c : Fin r → ℤ => ∑ i, c i • b i) = b.equivFun.symm :=
      funext fun c => (b.equivFun_symm_apply c).symm
    exact e ▸ b.equivFun.symm.bijective

/-- The matrices that `Canon.Link.IsSeifertMatrix` gives to a link of `ℝ³` read in period one are
its official Seifert matrices, if the link has a component. -/
theorem isSeifertMatrix_toPeriodOne_iff {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} :
    k.toPeriodOne.IsSeifertMatrix A ↔ 0 < n ∧ IsSeifertMatrix k A := by
  constructor
  · rintro ⟨S, hA⟩
    obtain ⟨ν, h, hν⟩ := exists_isOrientedSurface S
    exact ⟨S.numComponents_pos, S.carrier, ν, h, (isSeifertMatrix_iff_onSurface S h hν A).1 hA⟩
  · rintro ⟨hn, F, ν, h, hA⟩
    exact ⟨ofIsOrientedSurface hn h,
      (isSeifertMatrix_iff_onSurface (ofIsOrientedSurface hn h) h (fun _ _ => rfl) A).2 hA⟩

/-- The determinant in the sense of `Canon.Link.IsDeterminant` of a link of `ℝ³` read in period one
is its official determinant, if the link has a component. -/
theorem isDeterminant_toPeriodOne_iff {d : ℕ} :
    k.toPeriodOne.IsDeterminant d ↔ 0 < n ∧ IsDeterminant k d := by
  simp only [Canon.Link.IsDeterminant, isSeifertMatrix_toPeriodOne_iff, IsDeterminant, and_assoc,
    exists_and_left]
  rfl

/-- **Seifert matrices agree**: for every link `M` of period one with at least one component the
matrices in the sense of `Canon.Link.IsSeifertMatrix` are the official Seifert matrices of the same
link with period `2π`.  The empty link has official Seifert matrices, from closed surfaces, but none
in the other sense. -/
theorem isSeifertMatrix_iff {M : Canon.Link} {r : ℕ} {A : Matrix (Fin r) (Fin r) ℤ} :
    M.IsSeifertMatrix A ↔
      0 < M.numComponents ∧ IsSeifertMatrix (ofPeriodOne M (Equiv.refl _)) A := by
  rw [← isSeifertMatrix_toPeriodOne_iff, toPeriodOne_ofPeriodOne]

/-- **Determinants agree**: for every link `M` of period one with at least one component the number
`d` is a determinant in the sense of `Canon.Link.IsDeterminant` exactly when it is an official
determinant of the same link with period `2π`.  The empty link has an official determinant, from
closed surfaces, but none in the other sense. -/
theorem isDeterminant_iff {M : Canon.Link} {d : ℕ} :
    M.IsDeterminant d ↔ 0 < M.numComponents ∧ IsDeterminant (ofPeriodOne M (Equiv.refl _)) d := by
  rw [← isDeterminant_toPeriodOne_iff, toPeriodOne_ofPeriodOne]

end Published2.Links.Seifert
