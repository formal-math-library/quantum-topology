/-
The diagram with a split circle and a meridian of it added.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.DiscFamily
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SlamDunk
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.SpatialDiagram
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Births.UnknotUnique
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.LevelMoves.DottedPart

/-!
# The standard pair beside a diagram

In a tube off a split model of a diagram the second circle, dotted, with a meridian of it is a
standard pair: the dots are again an unlink of framings and linking numbers zero, and two such
pairs beside models of isotopic diagrams give isotopic diagrams.

## Main results

* `HandleCalculus.linkingMatrix_standardPair`, `HandleCalculus.exists_discs_standardPair`
* `HandleCalculus.isIsotopic_standardPair`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff
open Canon (SpatialFramedLink IsTubeSystem unitPoint)

namespace HandleCalculus

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {k l : ℕ} {τ : Fin k → ℝ × ℂ → E3} {σ : Fin l → ℝ × ℂ → E3} {T : ℝ × ℂ → E3}

/-- The tubes with the second ring of a tube off them are tubes. -/
theorem isTubeSystem_append_splitRing (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hτ : IsTubeSystem τ) (hd : ∀ i p q, τ i p ≠ T q) :
    IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T) :=
  hτ.append (isTubeSystem_splitRing hT) fun i _ => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨r, hr⟩ =>
    (splitRing_mem_range (T := T) r).elim fun q hq => hd i p q (hp.trans (hr.symm.trans hq.symm))

/-- The tubes with the meridian ring of the second ring of a tube off them are tubes. -/
theorem isTubeSystem_append_meridianRing (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hσ : IsTubeSystem σ) (hd : ∀ i p q, σ i p ≠ T q) :
    IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)) :=
  hσ.append (isTubeSystem_meridianRing (isTubeSystem_splitRing hT))
    fun i _ => disjoint_left.2 fun _ ⟨p, hp⟩ ⟨r, hr⟩ =>
      (meridianRing_mem_range (T := splitRing T) r).elim fun u hu =>
        (splitRing_mem_range (T := T) u).elim fun q hq =>
          hd i p q (hp.trans (hr.symm.trans (hu.symm.trans hq.symm)))

/-- The standard pair is apart from the rest. -/
theorem isApart_standardPair (hT : IsTubeSystem fun _ : Fin 1 => T)
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (hτT : ∀ i p q, τ i p ≠ T q) (hσT : ∀ i p q, σ i p ≠ T q)
    (hτσ : ∀ i l p q, τ i p ≠ σ l q) : (tubesLink hA').IsApart (tubesLink hB') :=
  fun a b s t e => lastTubes_mem hT hA' hτT hσT hτσ b (t, 0) (mem_iUnion.2 ⟨a, s, e⟩)

/-- The first components of the link of two systems of tubes are those of the first system. -/
theorem tubesLink_append_left {n m : ℕ} {ρ : Fin n → ℝ × ℂ → E3} {c : Fin m → ℝ × ℂ → E3}
    (h : IsTubeSystem (Fin.append ρ c)) (hρ : IsTubeSystem ρ) (i : Fin n) :
    (tubesLink h).curve (Fin.castAdd m i) = (tubesLink hρ).curve i ∧
      (tubesLink h).framingNumber (Fin.castAdd m i) = (tubesLink hρ).framingNumber i :=
  ⟨funext fun t => congrFun (Fin.append_left ρ c i) (t, 0),
    framingNumber_tubesLink_congr h hρ (Fin.append_left ρ c i)⟩

/-- The last components of the link of two systems of tubes are those of the second system. -/
theorem tubesLink_append_right {n m : ℕ} {ρ : Fin n → ℝ × ℂ → E3} {c : Fin m → ℝ × ℂ → E3}
    (h : IsTubeSystem (Fin.append ρ c)) (hc : IsTubeSystem c) (i : Fin m) :
    (tubesLink h).curve (Fin.natAdd n i) = (tubesLink hc).curve i ∧
      (tubesLink h).framingNumber (Fin.natAdd n i) = (tubesLink hc).framingNumber i :=
  ⟨funext fun t => congrFun (Fin.append_right ρ c i) (t, 0),
    framingNumber_tubesLink_congr h hc (Fin.append_right ρ c i)⟩

/-- The core of the second ring. -/
theorem splitRing_core (t : ℝ) : splitRing T (t, 0) = T (1 / 2, unitPoint t) :=
  IsTubeSystem.newTube_core t

variable (hT : IsTubeSystem fun _ : Fin 1 => T)
include hT

/-- **The dots of a standard pair** have framings and linking numbers zero. -/
theorem linkingMatrix_standardPair (hτ : IsTubeSystem τ) (hτ0 : (tubesLink hτ).linkingMatrix = 0)
    (hτT : ∀ i p q, τ i p ≠ T q) (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T)) :
    (tubesLink hA').linkingMatrix = 0 := by
  set L := tubesLink hA'
  have hleft : ∀ a, L.curve (Fin.castAdd 1 a) = (tubesLink hτ).curve a := fun a => funext fun t =>
    congrFun (Fin.append_left τ (fun _ : Fin 1 => splitRing T) a) (t, 0)
  have hsplit : ∀ b, L.curve (Fin.natAdd k b) = fun t => T (1 / 2, unitPoint t) := fun b =>
    funext fun t => (congrFun (Fin.append_right τ (fun _ : Fin 1 => splitRing T) b) (t, 0)).trans
      (splitRing_core t)
  have hcross : ∀ a b, L.linkingMatrix (Fin.natAdd k b) (Fin.castAdd 1 a) = 0 := fun a b => by
    refine (dif_neg fun e => (Fin.natAdd k b).val.lt_irrefl ?_).trans
      (Canon.linkingNumber_eq_of_eq_intCast _ ?_)
    · calc (Fin.natAdd k b).val = (Fin.castAdd 1 a).val := congrArg Fin.val e
        _ < k := a.isLt
        _ ≤ _ := Nat.le_add_right _ _
    · rw [hsplit, hleft, Int.cast_zero,
        show (fun t => T (1 / 2, unitPoint t)) = fun t => T (1 / 2, 1 * Canon.rimPoint t) from
          funext fun t => by rw [one_mul, Canon.rimPoint_eq, unitPoint, Circle.coe_exp]]
      refine Canon.gaussLinkingIntegral_eq_zero_of_disc (η := fun z => T (1 / 2, 1 * z))
        (hT.contDiff_slice _ _) (((tubesLink hτ).smooth a).of_le (by simp))
        ((tubesLink hτ).periodic a) fun z _ t => (hτT a (t, 0) _).symm
  ext x y
  show L.linkingMatrix x y = 0
  induction x using Fin.addCases with
  | left a =>
    induction y using Fin.addCases with
    | left c =>
      refine (SpatialFramedLink.linkingMatrix_eq_of_curves (Fin.castAdd_injective _ _).eq_iff.symm
        (hleft a) (hleft c) (funext fun t => ?_)).trans (congrFun (congrFun hτ0 a) c)
      show fderiv ℝ ((Fin.append τ fun _ : Fin 1 => splitRing T) (Fin.castAdd 1 a)) (t, 0)
        (0, 1) = _
      rw [Fin.append_left]
      rfl
    | right b => exact (L.isSymm_linkingMatrix.apply _ _).trans (hcross a b)
  | right b =>
    induction y using Fin.addCases with
    | left a => exact hcross a b
    | right b' =>
      rw [Subsingleton.elim b' b]
      refine (dif_pos rfl).trans ((framingNumber_tubesLink_congr hA' (isTubeSystem_splitRing hT)
        (k := b) (Fin.append_right _ _ b)).trans ?_)
      exact framingNumber_tubesLink (isTubeSystem_splitRing hT) hT.hasTubeFramings_newTube b

omit hT in
/-- The components of the diagram inside those of the standard pair. -/
theorem sublink_standardPair (hτ : IsTubeSystem τ) (hσ : IsTubeSystem σ)
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (h : (tubesLink hτ).IsApart (tubesLink hσ)) (h' : (tubesLink hA').IsApart (tubesLink hB')) :
    (pairLink h').toLink.sublink (sumEmbedding (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1))
      (Fin.castAddEmb 1 : Fin l ↪ Fin (l + 1))) = (pairLink h).toLink ∧
      ∀ i, sumEmbedding (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1))
        (Fin.castAddEmb 1 : Fin l ↪ Fin (l + 1)) i ∈ pairDots h' ↔ i ∈ pairDots h :=
  let ⟨h1, _, h3⟩ := sublink_sumEmbedding h h' (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1))
    (Fin.castAddEmb 1 : Fin l ↪ Fin (l + 1))
    (tubesLink_append_left hA' hτ) (tubesLink_append_left hB' hσ)
  ⟨h1, h3⟩

/-- **The dots of a standard pair bound disjoint discs** when those of the diagram do. -/
theorem exists_discs_standardPair (hτ : IsTubeSystem τ) (hσ : IsTubeSystem σ)
    (hτT : ∀ i p q, τ i p ≠ T q)
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (h : (tubesLink hτ).IsApart (tubesLink hσ)) (h' : (tubesLink hA').IsApart (tubesLink hB'))
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h).toLink (pairDots h) Δ) :
    ∃ Δ, IsSpanningDiscFamily (pairLink h').toLink (pairDots h') Δ := by
  obtain ⟨hsub, hdot⟩ := sublink_standardPair hτ hσ hA' hB' h h'
  set ι := sumEmbedding (Fin.castAddEmb 1 : Fin k ↪ Fin (k + 1))
    (Fin.castAddEmb 1 : Fin l ↪ Fin (l + 1))
  set a : Fin ((tubesLink hA').join (tubesLink hB') h').numComponents :=
    Fin.castAdd (l + 1) (Fin.natAdd k (0 : Fin 1))
  have hval : ∀ i, i ∈ pairDots h → (ι i).val < k := fun i hi => by
    rw [show i = Fin.castAdd l (⟨i.val, hi⟩ : Fin k) from Fin.ext rfl]
    simp [ι, sumEmbedding]
    exact hi
  have hdisc : ∀ z v, fderiv ℝ (fun z : ℂ => T (1 / 2, z)) z v =
      fderiv ℝ T (1 / 2, z) ((0 : ℝ), v) := fun z v => by
    have h0 : HasFDerivAt (fun z : ℂ => T (1 / 2, z)) ((fderiv ℝ T (1 / 2, z)).comp
        ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
      ((hT.contDiff 0).differentiable (by simp) ((1 / 2 : ℝ), z)).hasFDerivAt.comp z
        ((hasFDerivAt_const _ z).prodMk (hasFDerivAt_id z))
    rw [h0.fderiv]
    rfl
  obtain ⟨Δ, hΔ, -⟩ := exists_spanningDiscFamily_insert
    (exists_discs_of_sublink_eq hd ι hsub) (a := a)
    (fun ⟨i, hi, e⟩ => lt_irrefl k (lt_of_le_of_lt (Nat.le_add_right k 0)
      ((congrArg Fin.val e).symm.trans_lt (hval i hi))))
    (d := fun z : ℂ => T (1 / 2, z)) ((hT.contDiff 0).comp (contDiff_const.prodMk contDiff_id))
    (fun z _ v w e => by
      rw [hdisc, hdisc] at e
      exact congrArg Prod.snd ((hT.bijective_fderiv 0 _).1 e))
    (fun z _ w _ e => (hT.eq_imp 0 0 _ _ e).2.1)
    (fun t => by
      refine congrArg Knot.stereoInv ?_
      show _ = ((tubesLink hA').join (tubesLink hB') h').curve a ((2 * Real.pi)⁻¹ * t)
      refine Eq.trans ?_ (congrFun (SpatialFramedLink.join_curve_left h' _) _).symm
      show _ = (Fin.append τ fun _ : Fin 1 => splitRing T) (Fin.natAdd k 0) _
      rw [Fin.append_right, splitRing_core, unitPoint, Circle.coe_exp,
        mul_inv_cancel_left₀ Real.two_pi_pos.ne'])
    fun _ ⟨i, hi, e⟩ t z _ he => by
      subst e
      replace he := he.trans (congrArg (fun L => L i t) hsub)
      rw [show i = Fin.castAdd l (⟨i.val, hi⟩ : Fin k) from Fin.ext rfl] at he
      refine hτT ⟨i.val, hi⟩ ((2 * Real.pi)⁻¹ * t, 0) _
        ((Knot.stereoInv_injective he).trans ?_).symm
      exact congrFun (SpatialFramedLink.join_curve_left h ⟨i.val, hi⟩) _
  have hdots : insert a (ι '' pairDots h) = pairDots h' := by
    ext x
    constructor
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact (Fin.natAdd k (0 : Fin 1)).isLt
      · exact (hdot i).2 hi
    · intro (hx : x.val < k + 1)
      by_cases hxk : x.val < k
      · refine .inr ⟨Fin.castAdd l ⟨x.val, hxk⟩, hxk, Fin.ext ?_⟩
        simp [ι, sumEmbedding, -Fin.castAdd_mk]
      · exact .inl (Fin.ext (show x.val = k + 0 by omega))
  exact hdots ▸ ⟨Δ, hΔ⟩

omit hT

variable {k₁ l₁ : ℕ} {τ₁ : Fin k₁ → ℝ × ℂ → E3} {σ₁ : Fin l₁ → ℝ × ℂ → E3} {T₁ : ℝ × ℂ → E3}
  {D D₁ : KirbyDiagram}

/-- A split model of a diagram is isotopic up to directions to a split model of an isotopic one,
the dots going to the dots. -/
theorem exists_ambientIsotopy_models (hi : D.IsIsotopic D₁) {F G F₁ G₁ : SpatialFramedLink}
    {h : F.IsApart G} {h₁ : F₁.IsApart G₁}
    {q : Fin D.numComponents ≃ Fin (F.join G h).numComponents}
    {q₁ : Fin D₁.numComponents ≃ Fin (F₁.join G₁ h₁).numComponents}
    (hm : HasModel D.link (F.join G h) q) (hm₁ : HasModel D₁.link (F₁.join G₁ h₁) q₁)
    (hdot : ∀ i, i ∈ D.dotted ↔ (q i).val < F.numComponents)
    (hdot₁ : ∀ i, i ∈ D₁.dotted ↔ (q₁ i).val < F₁.numComponents) :
    ∃ (e : Fin (F.join G h).numComponents ≃ Fin (F₁.join G₁ h₁).numComponents)
      (ψ : Canon.AmbientIsotopy),
      (∀ x, ψ.toFun 1 '' range ((F.join G h).curve x) = range ((F₁.join G₁ h₁).curve (e x))) ∧
      (∀ x, (F₁.join G₁ h₁).framingNumber (e x) = (F.join G h).framingNumber x) ∧
      ∀ x, (e x).val < F₁.numComponents ↔ x.val < F.numComponents := by
  obtain ⟨b, hm⟩ := hm
  obtain ⟨b₁, hm₁⟩ := hm₁
  obtain ⟨π, ε, hiso, hfr, hdd⟩ := hi
  let ε' : Fin D₁.numComponents → Bool := fun x => xor (xor (ε x) (b (π x))) (b₁ x)
  have hiso' : (((D.link.toLink.reorient b).sublink π.toEmbedding).reorient ε').IsotopicB
      (D₁.link.toLink.reorient b₁) := by
    refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun x t => ?_)).trans (hiso.reorient b₁)
    simp only [Knot.Link.reorient_apply, Knot.Link.sublink_apply, Equiv.coe_toEmbedding, ε']
    cases ε x <;> cases b (π x) <;> cases b₁ x <;> simp [Knot.Link.flip]
  obtain ⟨ψ, g, H, K⟩ := (hm.transport (L' := ⟨D₁.link.toLink.reorient b₁, D₁.link.framing⟩) π ε'
    hiso' hfr).isIsotopicVia hm₁
  refine ⟨(π.trans q).symm.trans q₁, ψ, fun x => ?_, fun x => ?_, fun x => ?_⟩
  · have hrev : range ((F.join G h).curve x) =
        range (((F.join G h).reverseComponents fun i => ε' (π.symm (q.symm i))).curve x) := by
      show _ = range fun t =>
        if ε' (π.symm (q.symm x)) then (F.join G h).curve x (-t) else (F.join G h).curve x t
      cases ε' (π.symm (q.symm x))
      · rfl
      · exact ((Equiv.neg ℝ).surjective.range_comp ((F.join G h).curve x)).symm
    rw [hrev, ← range_comp]
    exact (congrArg range (funext (H x))).trans
      (((g x).strictMono.orderIsoOfSurjective _ (g x).surjective).surjective.range_comp
        ((F₁.join G₁ h₁).curve ((π.trans q).symm.trans q₁ x)))
  · exact (SpatialFramedLink.framingNumber_eq_of_isotopy
      (F := (F.join G h).reverseComponents fun i => ε' (π.symm (q.symm i)))
      ((π.trans q).symm.trans q₁) ψ g H K x).trans
      (SpatialFramedLink.framingNumber_reverseComponents _ _ x)
  · obtain ⟨y, rfl⟩ := (π.trans q).surjective x
    rw [Equiv.trans_apply, Equiv.trans_apply, ← Equiv.trans_apply π q y, Equiv.symm_apply_apply,
      ← hdot₁, hdd, hdot, Equiv.trans_apply]

/-- The meridian ring of a tube beside links which leave the tube free is a meridian. -/
theorem isMeridian_meridianRing (hT : IsTubeSystem fun _ : Fin 1 => T) {A : Canon.Link}
    {x : ℝ → E3} (hx : A.IsExtraCurve x) (hcore : ∀ t, T (t, 0) = x t)
    (havoid : ∀ i p t, T p ≠ A.curve i t) :
    (A.snoc hx).IsMeridian (Fin.last _) fun t => meridianRing T (t, 0) := by
  rw [show (fun t => meridianRing T (t, 0)) = fun t => T (0, unitPoint t) from
    funext fun t => IsTubeSystem.pairTube_core t]
  refine hT.isMeridian_circle 0 (fun t => ?_) fun i hi p t => ?_
  · simpa [Canon.Link.snoc] using hcore t
  · induction i using Fin.lastCases with
    | last => exact absurd rfl hi
    | cast i => simpa [Canon.Link.snoc] using havoid i p t

/-- The circle of a standard pair is a further curve beside the diagram, on the edge of a disc
off it. -/
theorem isExtraCurve_splitRing (hT : IsTubeSystem fun _ : Fin 1 => T) {A : Canon.Link}
    (havoid : ∀ i p t, T p ≠ A.curve i t) : A.IsExtraCurve fun t => splitRing T (t, 0) where
  smooth := (isTubeSystem_splitRing hT).coreLink.smooth ⟨0, Nat.one_pos⟩
  periodic := (isTubeSystem_splitRing hT).coreLink.periodic ⟨0, Nat.one_pos⟩
  deriv_ne_zero := (isTubeSystem_splitRing hT).coreLink.deriv_ne_zero ⟨0, Nat.one_pos⟩
  eq_imp s t e := ((isTubeSystem_splitRing hT).coreLink.eq_imp ⟨0, Nat.one_pos⟩ ⟨0, Nat.one_pos⟩
    s t e).2
  ne_curve i s t e := (splitRing_mem_range (T := T) (s, 0)).elim fun p hp =>
    havoid i p t (hp.trans e)

/-- The components of a standard pair: those of the diagram and the two new ones. -/
theorem exists_partsEquiv (k l : ℕ) :
    ∃ P : (Fin (k + l) ⊕ Fin 2) ≃ Fin ((k + 1) + (l + 1)),
      (∀ a, P (.inl (Fin.castAdd l a)) = Fin.castAdd (l + 1) (Fin.castAdd 1 a)) ∧
      (∀ b, P (.inl (Fin.natAdd k b)) = Fin.natAdd (k + 1) (Fin.castAdd 1 b)) ∧
      P (.inr 0) = Fin.castAdd (l + 1) (Fin.natAdd k 0) ∧
      P (.inr 1) = Fin.natAdd (k + 1) (Fin.natAdd l 0) := by
  refine ⟨((finSumFinEquiv.symm.sumCongr finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin k) (Fin l) (Fin 1) (Fin 1))).trans
    ((finSumFinEquiv.sumCongr finSumFinEquiv).trans finSumFinEquiv), fun a => ?_, fun b => ?_,
    ?_, ?_⟩ <;> simp
  · rw [show (0 : Fin 2) = Fin.castAdd 1 (0 : Fin 1) from rfl, finSumFinEquiv_symm_apply_castAdd]
    rfl
  · rw [show (1 : Fin 2) = Fin.natAdd 1 (0 : Fin 1) from rfl, finSumFinEquiv_symm_apply_natAdd]
    rfl

/-- The curves and framing numbers of a standard pair. -/
theorem curve_standardPair (hT : IsTubeSystem fun _ : Fin 1 => T) (hτ : IsTubeSystem τ)
    (hσ : IsTubeSystem σ) (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (h : (tubesLink hτ).IsApart (tubesLink hσ)) (h' : (tubesLink hA').IsApart (tubesLink hB'))
    {P : (Fin (k + l) ⊕ Fin 2) ≃ Fin ((k + 1) + (l + 1))}
    (hP : (∀ a, P (.inl (Fin.castAdd l a)) = Fin.castAdd (l + 1) (Fin.castAdd 1 a)) ∧
      (∀ b, P (.inl (Fin.natAdd k b)) = Fin.natAdd (k + 1) (Fin.castAdd 1 b)) ∧
      P (.inr 0) = Fin.castAdd (l + 1) (Fin.natAdd k 0) ∧
      P (.inr 1) = Fin.natAdd (k + 1) (Fin.natAdd l 0)) :
    (∀ x, ((tubesLink hA').join (tubesLink hB') h').curve (P (.inl x)) =
        ((tubesLink hτ).join (tubesLink hσ) h).curve x ∧
      ((tubesLink hA').join (tubesLink hB') h').framingNumber (P (.inl x)) =
        ((tubesLink hτ).join (tubesLink hσ) h).framingNumber x) ∧
    (((tubesLink hA').join (tubesLink hB') h').curve (P (.inr 0)) = fun t => splitRing T (t, 0)) ∧
    (((tubesLink hA').join (tubesLink hB') h').curve (P (.inr 1)) =
      fun t => meridianRing (splitRing T) (t, 0)) ∧
    ∀ i, ((tubesLink hA').join (tubesLink hB') h').framingNumber (P (.inr i)) = 0 := by
  obtain ⟨hl, hr, h0, h1⟩ := hP
  refine ⟨fun x => ?_, ?_, ?_, fun i => ?_⟩
  · induction x using Fin.addCases with
    | left a =>
      rw [hl]
      exact ⟨((SpatialFramedLink.join_curve_left h' _).trans
          (tubesLink_append_left hA' hτ a).1).trans
          (SpatialFramedLink.join_curve_left h a).symm,
        ((SpatialFramedLink.framingNumber_join_left h' _).trans
          (tubesLink_append_left hA' hτ a).2).trans
          (SpatialFramedLink.framingNumber_join_left h a).symm⟩
    | right b =>
      rw [hr]
      exact ⟨((SpatialFramedLink.join_curve_right h' _).trans
          (tubesLink_append_left hB' hσ b).1).trans
          (SpatialFramedLink.join_curve_right h b).symm,
        ((SpatialFramedLink.framingNumber_join_right h' _).trans
          (tubesLink_append_left hB' hσ b).2).trans
          (SpatialFramedLink.framingNumber_join_right h b).symm⟩
  · rw [h0]
    exact (SpatialFramedLink.join_curve_left h' _).trans
      (tubesLink_append_right hA' (isTubeSystem_splitRing hT) 0).1
  · rw [h1]
    exact (SpatialFramedLink.join_curve_right h' _).trans
      (tubesLink_append_right hB' (isTubeSystem_meridianRing (isTubeSystem_splitRing hT)) 0).1
  · fin_cases i
    · show ((tubesLink hA').join (tubesLink hB') h').framingNumber (P (.inr 0)) = 0
      rw [h0]
      exact ((SpatialFramedLink.framingNumber_join_left h' _).trans
        (tubesLink_append_right hA' (isTubeSystem_splitRing hT) 0).2).trans
        (framingNumber_tubesLink _ hT.hasTubeFramings_newTube _)
    · show ((tubesLink hA').join (tubesLink hB') h').framingNumber (P (.inr 1)) = 0
      rw [h1]
      exact ((SpatialFramedLink.framingNumber_join_right h' _).trans
        (tubesLink_append_right hB'
          (isTubeSystem_meridianRing (isTubeSystem_splitRing hT)) 0).2).trans
        (framingNumber_tubesLink _ (isTubeSystem_splitRing hT).hasTubeFramings_pairTube _)

/-- The numbering of the dots of a standard pair. -/
theorem val_lt_partsEquiv {P : (Fin (k + l) ⊕ Fin 2) ≃ Fin ((k + 1) + (l + 1))}
    (hP : (∀ a, P (.inl (Fin.castAdd l a)) = Fin.castAdd (l + 1) (Fin.castAdd 1 a)) ∧
      (∀ b, P (.inl (Fin.natAdd k b)) = Fin.natAdd (k + 1) (Fin.castAdd 1 b)) ∧
      P (.inr 0) = Fin.castAdd (l + 1) (Fin.natAdd k 0) ∧
      P (.inr 1) = Fin.natAdd (k + 1) (Fin.natAdd l 0)) (o : Fin (k + l) ⊕ Fin 2) :
    (P o).val < k + 1 ↔ Sum.elim (fun x => x.val < k) (fun i => i = 0) o := by
  obtain ⟨hl, hr, h0, h1⟩ := hP
  rcases o with x | i
  · induction x using Fin.addCases with
    | left a => rw [hl]; simp
    | right b => rw [hr]; simp; omega
  · fin_cases i
    · show (P (.inr 0)).val < k + 1 ↔ _
      rw [h0]; simp
    · show (P (.inr 1)).val < k + 1 ↔ _
      rw [h1]; simp; try omega

/-- **Standard pairs beside models of isotopic diagrams** give isotopic diagrams. -/
theorem isIsotopic_standardPair (hi : D.IsIsotopic D₁)
    (hT : IsTubeSystem fun _ : Fin 1 => T) (hτ : IsTubeSystem τ) (hσ : IsTubeSystem σ)
    (hA' : IsTubeSystem (Fin.append τ fun _ : Fin 1 => splitRing T))
    (hB' : IsTubeSystem (Fin.append σ fun _ : Fin 1 => meridianRing (splitRing T)))
    (hτT : ∀ i p q, τ i p ≠ T q) (hσT : ∀ i p q, σ i p ≠ T q)
    (h : (tubesLink hτ).IsApart (tubesLink hσ)) (h' : (tubesLink hA').IsApart (tubesLink hB'))
    {q : Fin D.numComponents ≃ Fin ((tubesLink hτ).join (tubesLink hσ) h).numComponents}
    (hm : HasModel D.link ((tubesLink hτ).join (tubesLink hσ) h) q)
    (hdot : ∀ i, i ∈ D.dotted ↔ (q i).val < k)
    (hT₁ : IsTubeSystem fun _ : Fin 1 => T₁) (hτ₁ : IsTubeSystem τ₁) (hσ₁ : IsTubeSystem σ₁)
    (hA₁ : IsTubeSystem (Fin.append τ₁ fun _ : Fin 1 => splitRing T₁))
    (hB₁ : IsTubeSystem (Fin.append σ₁ fun _ : Fin 1 => meridianRing (splitRing T₁)))
    (hτT₁ : ∀ i p q, τ₁ i p ≠ T₁ q) (hσT₁ : ∀ i p q, σ₁ i p ≠ T₁ q)
    (h₁ : (tubesLink hτ₁).IsApart (tubesLink hσ₁))
    (h₁' : (tubesLink hA₁).IsApart (tubesLink hB₁))
    {q₁ : Fin D₁.numComponents ≃ Fin ((tubesLink hτ₁).join (tubesLink hσ₁) h₁).numComponents}
    (hm₁ : HasModel D₁.link ((tubesLink hτ₁).join (tubesLink hσ₁) h₁) q₁)
    (hdot₁ : ∀ i, i ∈ D₁.dotted ↔ (q₁ i).val < k₁)
    (hF : ∀ i, (tubesLink hA').framingNumber i = 0)
    (hd : ∃ Δ, IsSpanningDiscFamily (pairLink h').toLink (pairDots h') Δ)
    (hF₁ : ∀ i, (tubesLink hA₁).framingNumber i = 0)
    (hd₁ : ∃ Δ, IsSpanningDiscFamily (pairLink h₁').toLink (pairDots h₁') Δ) :
    (pairDiagram h' hF hd).IsIsotopic (pairDiagram h₁' hF₁ hd₁) := by
  obtain ⟨e, ψ₀, hψ₀, hnum, hdd⟩ := exists_ambientIsotopy_models hi hm hm₁ hdot hdot₁
  let A := ((tubesLink hτ).join (tubesLink hσ) h).toLink
  let A₁ := ((tubesLink hτ₁).join (tubesLink hσ₁) h₁).toLink
  have hav : ∀ i p t, T p ≠ A.curve i t := fun i p t => by
    show _ ≠ ((tubesLink hτ).join (tubesLink hσ) h).curve i t
    induction i using Fin.addCases with
    | left a => rw [SpatialFramedLink.join_curve_left]; exact (hτT a (t, 0) p).symm
    | right b => rw [SpatialFramedLink.join_curve_right]; exact (hσT b (t, 0) p).symm
  have hav₁ : ∀ i p t, T₁ p ≠ A₁.curve i t := fun i p t => by
    show _ ≠ ((tubesLink hτ₁).join (tubesLink hσ₁) h₁).curve i t
    induction i using Fin.addCases with
    | left a => rw [SpatialFramedLink.join_curve_left]; exact (hτT₁ a (t, 0) p).symm
    | right b => rw [SpatialFramedLink.join_curve_right]; exact (hσT₁ b (t, 0) p).symm
  have hdisc : ∀ {S : ℝ × ℂ → E3}, IsTubeSystem (fun _ : Fin 1 => S) →
      ContDiff ℝ ∞ (fun z : ℂ => S (1 / 2, z)) ∧
      (∀ z, Injective (fderiv ℝ (fun z : ℂ => S (1 / 2, z)) z)) ∧
      InjOn (fun z : ℂ => S (1 / 2, z)) (closedBall 0 1) ∧
      range (fun t => splitRing S (t, 0)) = (fun z : ℂ => S (1 / 2, z)) '' sphere 0 1 := by
    intro S hS
    refine ⟨(hS.contDiff 0).comp (contDiff_const.prodMk contDiff_id), fun z v w e => ?_,
      fun z _ w _ e => (hS.eq_imp 0 0 _ _ e).2.1, ?_⟩
    · have h0 : HasFDerivAt (fun z : ℂ => S (1 / 2, z)) ((fderiv ℝ S (1 / 2, z)).comp
          ((0 : ℂ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℂ))) z :=
        ((hS.contDiff 0).differentiable (by simp) ((1 / 2 : ℝ), z)).hasFDerivAt.comp z
          ((hasFDerivAt_const _ z).prodMk (hasFDerivAt_id z))
      rw [h0.fderiv] at e
      exact congrArg Prod.snd ((hS.bijective_fderiv 0 _).1 e)
    · rw [← Canon.range_rimPoint, ← range_comp]
      refine congrArg range (funext fun t => ?_)
      rw [comp_apply, splitRing_core, Canon.rimPoint_eq, unitPoint, Circle.coe_exp]
  obtain ⟨hd1, hd2, hd3, hd4⟩ := hdisc hT
  obtain ⟨hd1', hd2', hd3', hd4'⟩ := hdisc hT₁
  have hmer : ∀ {S : ℝ × ℂ → E3} {L : Canon.Link} (hS : IsTubeSystem fun _ : Fin 1 => S)
      (hS' : ∀ i p t, S p ≠ L.curve i t),
      (L.snoc (isExtraCurve_splitRing hS hS')).IsMeridian (Fin.last _)
        fun t => meridianRing (splitRing S) (t, 0) := fun {S L} hS hS' =>
    isMeridian_meridianRing (isTubeSystem_splitRing hS) _ (fun t => rfl) fun i p t e =>
      (splitRing_mem_range (T := S) p).elim fun r hr => hS' i r t (hr.trans e)
  obtain ⟨χ, hχA, hχx, hχc⟩ := Canon.Link.exists_ambientIsotopy_pair e ψ₀ hψ₀
    (isExtraCurve_splitRing hT hav) (isExtraCurve_splitRing hT₁ hav₁) hd1 (fun z _ => hd2 z) hd3
    (fun z _ hz => let ⟨i, t, e⟩ := mem_iUnion.1 hz; hav i _ t e.symm) hd4 hd1'
    (fun z _ => hd2' z) hd3' (fun z _ hz => let ⟨i, t, e⟩ := mem_iUnion.1 hz; hav₁ i _ t e.symm)
    hd4' (hmer hT hav) (hmer hT₁ hav₁)
  obtain ⟨P, hP⟩ := exists_partsEquiv k l
  obtain ⟨P₁, hP₁⟩ := exists_partsEquiv k₁ l₁
  obtain ⟨hold, hx, hc, hnew⟩ := curve_standardPair hT hτ hσ hA' hB' h h' hP
  obtain ⟨hold₁, hx₁, hc₁, hnew₁⟩ := curve_standardPair hT₁ hτ₁ hσ₁ hA₁ hB₁ h₁ h₁' hP₁
  let E : Fin ((k + 1) + (l + 1)) ≃ Fin ((k₁ + 1) + (l₁ + 1)) :=
    P.symm.trans ((Equiv.sumCongr e (Equiv.refl (Fin 2))).trans P₁)
  have hE : ∀ o, E (P o) = P₁ (Sum.map e id o) := fun o =>
    (congrArg (fun x => P₁ (Equiv.sumCongr e (Equiv.refl (Fin 2)) x)) (P.symm_apply_apply o)).trans
      (by cases o <;> rfl)
  have hq : ∀ o, χ.toFun 1 '' range (((tubesLink hA').join (tubesLink hB') h').curve (P o)) =
      range (((tubesLink hA₁).join (tubesLink hB₁) h₁').curve (E (P o))) ∧
      ((tubesLink hA₁).join (tubesLink hB₁) h₁').framingNumber (E (P o)) =
        ((tubesLink hA').join (tubesLink hB') h').framingNumber (P o) := fun o => by
    rw [hE]
    rcases o with x | i
    · show _ = range (((tubesLink hA₁).join (tubesLink hB₁) h₁').curve (P₁ (.inl (e x)))) ∧
        ((tubesLink hA₁).join (tubesLink hB₁) h₁').framingNumber (P₁ (.inl (e x))) = _
      rw [(hold x).1, (hold x).2, (hold₁ (e x)).1, (hold₁ (e x)).2]
      exact ⟨hχA x, hnum x⟩
    · refine ⟨?_, (hnew₁ i).trans (hnew i).symm⟩
      show _ = range (((tubesLink hA₁).join (tubesLink hB₁) h₁').curve (P₁ (.inr i)))
      fin_cases i
      · exact ((congrArg (fun c => χ.toFun 1 '' range c) hx).trans hχx).trans
          (congrArg range hx₁).symm
      · exact ((congrArg (fun c => χ.toFun 1 '' range c) hc).trans hχc).trans
          (congrArg range hc₁).symm
  obtain ⟨r, hr⟩ := exists_isIsotopicVia_of_image (F := (tubesLink hA').join (tubesLink hB') h')
    (G := (tubesLink hA₁).join (tubesLink hB₁) h₁') E χ
    (fun x => by obtain ⟨o, rfl⟩ := P.surjective x; exact (hq o).1)
    fun x => by obtain ⟨o, rfl⟩ := P.surjective x; exact (hq o).2
  have hmS : HasModel (pairDiagram h' hF hd).link ((tubesLink hA').join (tubesLink hB') h')
      (Equiv.refl _) :=
    ⟨fun _ => false, ⟨Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun _ _ => rfl), fun _ => rfl⟩⟩
  obtain ⟨b, hb⟩ := hmS.isotopicVia hr
  obtain ⟨_, hfin⟩ := exists_isIsotopic_pairDiagram (D := pairDiagram h' hF hd) h₁' hF₁ hb
    fun x => by
      obtain ⟨o, rfl⟩ := P.surjective x
      show (P o).val < k + 1 ↔ (E (P o)).val < k₁ + 1
      rw [hE, val_lt_partsEquiv hP, val_lt_partsEquiv hP₁]
      cases o with
      | inl x => exact (hdd x).symm
      | inr i => rfl
  exact hfin

end HandleCalculus

end
