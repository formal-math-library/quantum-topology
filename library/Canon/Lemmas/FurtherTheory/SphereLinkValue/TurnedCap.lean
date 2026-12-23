import Canon.Knot.SelfLinking
import Canon.Lemmas.Diagram.PlaneCircles
import Canon.Lemmas.FurtherTheory.SphereLinkValue.ClosedTangles
import Canon.Lemmas.FurtherTheory.SphereLinkValue.CutExistence
import Canon.Lemmas.Kontsevich.Combinatorial.WordIsotopy
import Canon.Lemmas.Knot.FramedComponent
import Canon.Lemmas.Knot.PushoffLinkingNumber
import Canon.Lemmas.Tangle.LoopReversal
import Canon.Lemmas.Tangle.SkeletonLink
import Canon.Lemmas.Tangle.TwistedCapClosure
import Canon.Lemmas.Tangle.WordWrithe

/-!
# The unknot with a framing is cut open to a cap with twists

The little arc below a cap whose first strand makes `l` full twists closes it to an unknot with
the framing `l`.

## Main definitions and results

* `FurtherTheory.turnedCap`: the cap.
* `FurtherTheory.exists_isCutTangle_turnedCap`: it is cut out of an unknot with the framing `l`.
-/

open Set Lyubashenko CategoryTheory MonoidalCategory TangleB Autonomous.WordCat
open scoped Manifold Topology

namespace FurtherTheory

/-- Two strands, the first of which makes `l` full twists. -/
noncomputable def turnedStrands (l : ℤ) : FramedHom [false, true] [false, true] :=
  FramedHom.stacking.tensor (FramedHom.stacking.real (RibbonCat.twistAut false ^ l).hom)
    (FramedHom.strands [true])

/-- The cap whose first strand makes `l` full twists. -/
noncomputable def turnedCap (l : ℤ) : FT.of (cutWord 1) ⟶ FT.of [] :=
  FramedHom.stacking.comp (turnedStrands l) (FramedHom.cap true)

section Word

/-- The signs of the crossings of curls add up to their number. -/
theorem sum_slabSign_twistSlabs (l : ℤ) (s : Bool) (L R : List Bool) :
    ((twistSlabs l s L R).map slabSign).sum = l := by
  have key : ∀ (p : Bool) (k : ℕ),
      ((List.replicate k (curlSlabs p s L R)).flatten.map slabSign).sum =
        k * (if p then 1 else -1) := by
    intro p k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.map_append, List.sum_append, ih]
      cases p <;> simp [curlSlabs, slabSign, add_comm]
  rw [twistSlabs, key]
  rcases lt_trichotomy l 0 with h | h | h <;> simp [h, not_lt.2 h.le, abs_of_neg, abs_of_pos]

/-- The class of the word of one generator. -/
theorem wordClass_singleton {v w : List Bool} (g : Gen RibbonCat.sig)
    (h : IsPath v [⟨[], g, []⟩] w) {f : FramedHom v w} (hf : HEq (RibbonCat.genClass g) f) :
    FramedHom.stacking.wordClass [⟨[], g, []⟩] h = f := by
  obtain rfl : v = _ := h.1
  obtain rfl : _ = w := h.2
  have e := FramedHom.stacking.strands_nil_tensor
    (FramedHom.stacking.tensor (RibbonCat.genClass g) (FramedHom.strands []))
  exact (FramedHom.stacking.comp_strands _).trans
    (eq_of_heq (((heq_of_eq e).trans (FramedHom.stacking.tensor_strands_nil _)).trans hf))

/-- The curve of a cap with `l` twists, closed by a little arc, has the self-linking number `l`. -/
theorem selfLinking_eq_of_turnedCap (l : ℤ) {P : FramedTangleB 0 1}
    (hP : FramedHom.IsClassOf (cutCups 1 ≫ turnedCap l) P) : P.selfLinking 0 = l := by
  have h₁ : IsPath (S := RibbonCat.sig) [] [⟨[], .cup false, []⟩] [false, true] := ⟨rfl, rfl⟩
  have h₂ := isPath_twistSlabs l false [] [true]
  have h₃ : IsPath (S := RibbonCat.sig) [false, true] [⟨[], .cap true, []⟩] [] := ⟨rfl, rfl⟩
  have e : FramedHom.stacking.wordClass _ (h₁.append (h₂.append h₃)) = cutCups 1 ≫ turnedCap l := by
    have e₂ : FramedHom.stacking.wordClass _ h₂ = turnedStrands l :=
      (FramedHom.stacking.wordClass_twistSlabs l false [] [true] h₂).trans
        (FramedHom.stacking.strands_nil_tensor _)
    rw [cutCups_one]
    refine (FramedHom.stacking.wordClass_append h₁ (h₂.append h₃)).trans
      (congrArg₂ FramedHom.stacking.comp (wordClass_singleton _ h₁ HEq.rfl) ?_)
    exact (FramedHom.stacking.wordClass_append h₂ h₃).trans
      (congrArg₂ FramedHom.stacking.comp e₂ (wordClass_singleton _ h₃ HEq.rfl))
  obtain ⟨a, c, T, hb, hv, hT, hW⟩ := exists_isMorseWord_of_isPath _ (h₁.append (h₂.append h₃))
  have hc := FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ T hb hv hW
    (h₁.append (h₂.append h₃)) hT.1
  rw [e] at hc
  obtain ⟨rfl, rfl⟩ := hc.components hP
  obtain ⟨τ, hτ⟩ := (hc.freeEndIsotopic hP).exists_perm_selfLinking_eq
  have h := hτ 0
  rw [Subsingleton.elim (τ 0) 0] at h
  rw [h, ← (boardNumber_of_isBlackboard hb).2, hW.boardNumber_eq_sum_slabSign]
  simp [sum_slabSign_twistSlabs, slabSign]

end Word

section Unframed

/-- Tangles that agree up to framing have composites that agree up to framing. -/
theorem exists_isClassOf_comp_freeEndIsotopic {u v w : List Bool} {f f' : FramedHom u v}
    {g g' : FramedHom v w} {a₁ c₁ a₂ c₂ a c : ℕ} {S S' : FramedTangleB a₁ c₁}
    {T T' : FramedTangleB a₂ c₂} {U : FramedTangleB a c} (hS : f.IsClassOf S)
    (hS' : f'.IsClassOf S') (hT : g.IsClassOf T) (hT' : g'.IsClassOf T')
    (i : S.toTangleB.FreeEndIsotopic S'.toTangleB) (j : T.toTangleB.FreeEndIsotopic T'.toTangleB)
    (hU : (FramedHom.stacking.comp f g).IsClassOf U) :
    ∃ V : FramedTangleB a c, (FramedHom.stacking.comp f' g').IsClassOf V ∧
      U.toTangleB.FreeEndIsotopic V.toTangleB := by
  obtain ⟨_, _, _, _, _, _, S₁, T₁, U₁, hS₁, hT₁, hU₁, hP⟩ :=
    (FramedHom.stacking.isComp_iff f g _).2 rfl
  obtain ⟨_, _, _, _, _, _, S₂, T₂, U₂, hS₂, hT₂, hU₂, hP'⟩ :=
    (FramedHom.stacking.isComp_iff f' g' _).2 rfl
  obtain ⟨rfl, rfl⟩ := hS₁.components hS
  obtain ⟨rfl, rfl⟩ := hT₁.components hT
  obtain ⟨rfl, rfl⟩ := hS₂.components hS'
  obtain ⟨rfl, rfl⟩ := hT₂.components hT'
  obtain ⟨rfl, rfl⟩ := hU₁.components hU
  have i' := (hS₁.freeEndIsotopic hS).toTangleB.trans
    (i.trans (hS'.freeEndIsotopic hS₂).toTangleB)
  have j' := (hT₁.freeEndIsotopic hT).toTangleB.trans
    (j.trans (hT'.freeEndIsotopic hT₂).toTangleB)
  obtain ⟨rfl, rfl⟩ := hP.1.components_eq_of_freeEndIsotopic hP'.1 j' i'
  exact ⟨U₂, hU₂, (hU.freeEndIsotopic hU₁).toTangleB.trans (hP.1.freeEndIsotopic_congr hP'.1 j' i')⟩

/-- The cap with twists has a member, which is a cap when its framing is forgotten. -/
theorem exists_isClassOf_turnedCap (l : ℤ) : ∃ T : FramedTangleB 1 0,
    FramedHom.IsClassOf (turnedCap l) T ∧ T.toTangleB.FreeEndIsotopic (TangleB.cap true) := by
  have hV : (turnedStrands l).IsClassOf ((FramedTangleB.strands [false, true]).twistArcs
      fun i => if (i : ℕ) = 0 then l else 0) := by
    have h := FramedHom.stacking.isClassOf_tensor_twistArcs l false [] [true]
    rw [FramedHom.stacking.strands_nil_tensor] at h
    exact h
  obtain ⟨a, c, T, hT⟩ := FramedHom.exists_isClassOf (turnedCap l)
  have hcap : (FramedHom.cap true).IsClassOf (FramedTangleB.cap true) := FramedHom.isClassOf_mk _ _
  obtain ⟨V, hV, i⟩ := exists_isClassOf_comp_freeEndIsotopic (f' := FramedHom.strands [false, true])
    hV (FramedHom.isClassOf_mk _ _) hcap hcap
    (TangleB.FreeEndIsotopic.refl _) (TangleB.FreeEndIsotopic.refl _) hT
  rw [FramedHom.stacking.strands_comp] at hV
  obtain ⟨rfl, rfl⟩ := hV.components hcap
  exact ⟨T, hT, i.trans (hV.freeEndIsotopic hcap).toTangleB⟩

/-- The cap with twists has no closed component and joins the two ends of its pair. -/
theorem noCircles_admits_turnedCap (l : ℤ) : FramedHom.NoCircles (turnedCap l) ∧
    FramedHom.Admits (turnedCap l) ((endLabels 1).map Fin.val) ([] : List ℕ) :=
  let ⟨_, hT, i⟩ := exists_isClassOf_turnedCap l
  ⟨⟨_, _, hT⟩, hT.admits_iff.2 (i.admits_iff.2 ((TangleB.admits_cap_iff true).2 ⟨0, rfl, rfl⟩))⟩

/-- A knot in the plane of the first and the third coordinate is the unknot. -/
theorem isotopicB_unknot_of_planar
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) 1}
    (h : ∀ i t, K i t 1 = 0) : K.IsotopicB Knot.unknot := by
  have h' : ∀ i t, K.mapEquiv (Knot.rotX (Real.pi / 2)) i t 2 = 0 := fun i t =>
    (Knot.rotX_apply_two _ _).trans (by rw [h, Real.cos_pi_div_two, zero_mul, mul_zero, add_zero])
  have hD := Diagram.PlaneDiagram.isDiagramOf_ofLinkInjective _
    (Knot.vertProj_deriv_ne_zero_of_flat _ h') (Knot.sameParam_of_vertProj_eq_of_flat _ h')
  exact (K.isotopic_mapEquiv_rotX _).trans (hD.isotopic_unknot_of_crossingNumber_le_two
    (by rw [Diagram.PlaneDiagram.crossingNumber_ofLinkInjective]; norm_num))

/-- Closed tangles that are isotopic with free ends and have one curve each have isotopic links. -/
theorem isotopicB_circleLink_of_freeEndIsotopic {T T' : TangleB 0 1} (h : T.FreeEndIsotopic T') :
    T.circleLink.IsotopicB T'.circleLink := by
  obtain ⟨T₁, hT₁, F, hF, h0, h1⟩ := h
  exact Knot.Link.equivalent_iff_isotopic.1
    (hT₁.isotopicB_circleLink.equivalent.trans (h0.equivalent_circleLink.trans
      (hF.isotopic_circleLink.equivalent.trans h1.equivalent_circleLink)))

end Unframed

/-- The framed link of a closed tangle in Euclidean space. -/
noncomputable def euclidLink {n : ℕ} (P : FramedTangleB 0 n) :
    Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) n :=
  affineImage P.circleFramedLink tripleOfEuclid.symm 0

/-- The self-linking number of a closed tangle with one curve is that of its framed link in
Euclidean space. -/
theorem isSelfLinkingNumber_euclidLink {P : FramedTangleB 0 1} {l : ℤ} (h : P.selfLinking 0 = l)
    (i : Fin 1) : ((euclidLink P).component i).IsSelfLinkingNumber l := by
  obtain ⟨ε₀, h₀, hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 (P.eventually_pushOffLinking_eq 0)
  rw [Subsingleton.elim i 0, Knot.FramedLink.component_zero]
  refine (euclidLink P).exists_pos_forall_link_pushoff 0 h₀ fun ε h1 h2 => ?_
  have h3 : P.pushOffLinking 0 ε = l := (hε ⟨h1, h2⟩).trans h
  have hπ : (2 * Real.pi) ≠ 0 := by positivity
  rw [FramedTangleB.pushOffLinking, div_eq_iff (by positivity)] at h3
  have h4 := GaussLinking.gaussLinking_comp_mul_left hπ (2 * Real.pi)
    (fun s => P.circle 0 (s / (2 * Real.pi)))
    fun s => P.circle 0 (s / (2 * Real.pi)) + ε • P.circleFrame 0 (s / (2 * Real.pi))
  simp only [div_self hπ, mul_div_cancel_left₀ _ hπ] at h4
  refine Eq.trans ?_ ((h4.symm.trans h3).trans (mul_comm _ _))
  refine congrArg₂ (GaussLinking.gaussLinking (2 * Real.pi)) (funext fun s => ?_)
    (funext fun s => ?_)
  · exact congrArg tripleOfEuclid (add_zero _)
  · refine (congrArg tripleOfEuclid (congrArg (· + _) (add_zero _))).trans ?_
    rfl

/-- A closed tangle with one curve that is, without its framing, isotopic to one in the plane of
the picture is an unknot. -/
theorem isotopicB_unknot_euclidLink {P U : FramedTangleB 0 1}
    (h : P.toTangleB.FreeEndIsotopic U.toTangleB) (hU : ∀ t, (U.circle 0 t).2.1 = 0) :
    (euclidLink P).toLink.IsotopicB Knot.unknot := by
  have hm : ∀ x, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      tripleOfEuclid.symm x) := fun x => by
    rw [mfderiv_eq_fderiv, tripleOfEuclid.symm.fderiv]
    exact tripleOfEuclid.symm.injective
  have h' := (isotopicB_circleLink_of_freeEndIsotopic h).map tripleOfEuclid.symm
    tripleOfEuclid.symm.contDiff.contMDiff tripleOfEuclid.symm.injective hm
  refine (Knot.Link.IsotopicB.of_eq (Knot.Link.ext fun i t => add_zero _)).trans
    (h'.trans (isotopicB_unknot_of_planar fun i t => ?_))
  rw [Subsingleton.elim i 0]
  exact hU _

/-- **A cap with `l` twists is cut out of an unknot with the framing `l`.** -/
theorem exists_isCutTangle_turnedCap (l : ℤ) :
    ∃ (K : Knot.FramedLink (ℝ × ℝ × ℝ) 1) (K' : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1),
      IsCutTangle (turnedCap l) K ∧
      (∀ i t, K'.toFun i t = !₂[(K.toFun i t).1, (K.toFun i t).2.1, (K.toFun i t).2.2]) ∧
      (∀ i t, K'.framing i t = !₂[(K.framing i t).1, (K.framing i t).2.1, (K.framing i t).2.2]) ∧
      (∀ i, (K'.component i).IsSelfLinkingNumber l) ∧ K'.toLink.IsotopicB Knot.unknot := by
  obtain ⟨T, hT, iT⟩ := exists_isClassOf_turnedCap l
  obtain ⟨L, hn, hA, a, b, c, d, S, T', P, hS, hT', hP, hE, -⟩ := exists_isCutTangle_of_admits
    (noCircles_admits_turnedCap l).1 (noCircles_admits_turnedCap l).2
  have hc := FramedHom.stacking.isClassOf_comp hS hT' hP
  have hcup : FramedHom.IsClassOf (cutCups 1) (FramedTangleB.cup false) :=
    cutCups_one ▸ FramedHom.isClassOf_mk _ _
  have hcap : (FramedHom.cap true).IsClassOf (FramedTangleB.cap true) := FramedHom.isClassOf_mk _ _
  obtain ⟨V, hV, i⟩ := exists_isClassOf_comp_freeEndIsotopic hcup hcup hT hcap
    (TangleB.FreeEndIsotopic.refl _) iT hc
  obtain ⟨U, hU, hp⟩ := FramedTangleB.exists_isProduct_cap_cup_planar
  have hU' := hV.freeEndIsotopic (FramedHom.stacking.isClassOf_comp hcup hcap hU)
  refine ⟨P.circleFramedLink, euclidLink P, ⟨hn, hA, a, b, c, d, S, T', P, hS, hT', hP, hE,
    Knot.FramedLink.IsotopicB.refl _⟩, fun i t => add_zero _, fun i t => rfl,
      isSelfLinkingNumber_euclidLink (selfLinking_eq_of_turnedCap l hc),
      isotopicB_unknot_euclidLink (i.trans hU'.toTangleB) fun t => (hp t).1⟩

end FurtherTheory
