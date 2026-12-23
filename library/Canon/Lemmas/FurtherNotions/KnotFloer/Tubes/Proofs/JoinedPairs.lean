/-
Lemmas only: one sign for the replacement of a lower system by a joined one.
-/
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StagesAtKnot
import Canon.Lemmas.FurtherNotions.KnotFloer.Tubes.Proofs.JoinedTransfer
import Canon.Lemmas.FurtherProofs.FloerNaturality.References.Proofs.TorsionGuards
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.Backgrounds

/-!
# The sign of a replacement

Let two lower systems `b` and `b'` be joined.  Any finite number of upper systems has one system
`t` near `b` in general position to everything.  Replacing `b` by `t` and `t` by `b'` shows that for
all these upper systems the signs of the generators that carry homology change by the same sign, and
that their absolute degrees stay.

## Main results

* `FurtherNotions.KnotFloer.eventually_isAdmissible_cons`: background families keep admissibility.
* `FurtherNotions.KnotFloer.exists_sign_of_joined`: the sign.
-/

open Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerTheory.AbsoluteGrading FloerAnalysis.FlavourLevels FurtherProofs.FloerNaturality Manifold3
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles crosses_swap)

noncomputable section

namespace FurtherNotions.KnotFloer

variable {E : PointedDiagram} {n : ℕ} {e : Fin E.d → Circle → E.Surface}
  {c : Fin n → Fin E.d → Circle → E.Surface}

/-- **Background families keep admissibility.** -/
theorem eventually_isAdmissible_cons (h : AreFamilies E c) (hA : h.multi.IsAdmissible) :
    ∀ᶠ t in backgrounds E e, MOV.SystemsJoined (range E.w) e t ∧
      ∃ h' : AreFamilies E (Fin.cons t c : Fin (n + 1) → _), h'.multi.IsAdmissible := by
  let M := h.multi
  have hcl : ∀ i, IsClosed (circleSet (c i)) := fun i => isClosed_iUnion_of_finite fun m =>
    (isCompact_range ((h.isDiagramFamily i).isSmoothEmbedding m).isEmbedding.continuous).isClosed
  have hX : (⋃ i, ⋃ j, ⋃ (_ : i ≠ j), circleSet (c i) ∩ circleSet (c j)).Finite :=
    finite_iUnion fun i => finite_iUnion fun j => finite_iUnion fun hij => finite_curves_inter
      (M.isCurveFamily_curve i) (M.isCurveFamily_curve j) (h.crosses i j hij)
  filter_upwards [eventually_isBackground (e := e) (C := ⋃ i, circleSet (c i)) (F := range c)
    (isClosed_iUnion_of_finite hcl) (disjoint_iUnion_right.2 fun i => disjoint_left.2 (by
      rintro _ ⟨m, rfl⟩ hm
      exact (h.isDiagramFamily i).w_notMem m hm)) hX (finite_range c)
    (forall_mem_range.2 h.isDiagramFamily)] with t ht
  have hXt : ∀ i j, i ≠ j → Disjoint (circleSet (c i) ∩ circleSet (c j)) (circleSet t) :=
    fun i j hij => ht.disjoint.mono_left fun x hx => by
      simp only [mem_iUnion]
      exact ⟨i, j, hij, hx⟩
  have hf : M.IsFurtherFamily t :=
    ⟨ht.isDiagramFamily.isSmoothEmbedding, ht.isDiagramFamily.disjoint, ht.isDiagramFamily.w_notMem,
      ht.isDiagramFamily.component, fun i => ht.crosses _ (mem_range_self i), fun i j hij =>
        (hXt i j hij).inter_eq⟩
  have he : Injective (Fin.cons (Fin.last n) Fin.castSucc : Fin (n + 1) → Fin (n + 1)) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi, Fin.castSucc_injective n⟩
  let N := (M.addFamily hf).face _ he (h.two_le.trans n.le_succ)
  have hc : N.curve = (Fin.cons t c : Fin (n + 1) → _) := by
    funext i
    cases i using Fin.cases with
    | zero => simp [N]
    | succ i => simp [N, M]
  have hN : ∃ h' : AreFamilies E N.curve, h'.multi.IsAdmissible :=
    ⟨⟨N.two_le, fun i => ⟨N.curve_isSmoothEmbedding i, N.curve_disjoint i, fun m => N.w_notMem m i,
      N.component i⟩, N.transverse, fun _ _ _ => circleSet_inter_eq_empty N⟩,
      isAdmissible_face (ht.hasTips.isAdmissible (h := hf) hA) he (h.two_le.trans n.le_succ)⟩
  rw [hc] at hN
  exact ⟨ht.joined, hN⟩

variable {a b b' : Fin E.d → Circle → E.Surface} {δ : PointedDegree}

/-- Two families of an admissible diagram make an admissible multi-diagram. -/
theorem exists_areFamilies_pair (hb : IsDiagramFamily E b) (ha : IsDiagramFamily E a)
    (hx : CurveFamily.Crosses b a) (hA : (withCircles hb ha hx).IsAdmissible) :
    ∃ h : AreFamilies E ![b, a], h.multi.IsAdmissible := by
  refine ⟨⟨le_rfl, fun i => ?_, fun i j hij => ?_, fun i j l hij hjl hil => by omega⟩, ?_⟩
  · fin_cases i
    exacts [hb, ha]
  · fin_cases i <;> fin_cases j
    exacts [absurd rfl hij, hx, crosses_swap hx, absurd rfl hij]
  · exact isAdmissible_twoFamilies hA

/-- When `b` is replaced by `t`, the signs of the homology with `a` change by `ε`, and its absolute
degrees stay. -/
def ChangesSigns (δ : PointedDegree) (E : PointedDiagram) (b t a : Fin E.d → Circle → E.Surface)
    (ε : ℤˣ) : Prop :=
  ∀ (hb : IsDiagramFamily E b) (ht : IsDiagramFamily E t) (ha : IsDiagramFamily E a)
    (hx : CurveFamily.Crosses b a) (hx' : CurveFamily.Crosses t a) (q r : ℚ) (η : ℤˣ),
    HasHat δ (withCircles hb ha hx) (signSet δ (withCircles hb ha hx) q η) r ↔
      HasHat δ (withCircles ht ha hx') (signSet δ (withCircles ht ha hx') q (ε * η)) r

variable (hδ : IsMoveDegree δ) (hp : HasProductDegree δ) (hk : E.k = 1)
include hδ hp hk

/-- **One of the sign changes of two joined systems in general position.** -/
theorem exists_sign_of_areFamilies {t : Fin E.d → Circle → E.Surface} (ht : IsDiagramFamily E t)
    (hb : IsDiagramFamily E b) (htb : CurveFamily.Crosses t b)
    (hA : (withCircles ht hb htb).IsAdmissible) (hj : MOV.SystemsJoined (range E.w) t b) :
    ∃ ε : ℤˣ, ∀ a, (∃ h : AreFamilies E ![t, b, a], h.multi.IsAdmissible) →
      ChangesSigns δ E b t a ε := by
  obtain ⟨ε, hε⟩ := exists_sign_of_systemsJoined (E := withCircles ht hb htb) hδ hk hA hj
  refine ⟨ε, fun a ⟨h, hM⟩ hb ht ha hx hx' q r η => ?_⟩
  refine hasHat_signSet_iff (D := h.multi) (i := 0) (j := 1) (l := 2) hδ hp hk hM (by decide)
    (by decide) (by decide) (fun m => ?_) hε
  have key : ∀ {s u : Fin E.d → Circle → E.Surface}, MOV.SystemsJoined (range E.w) s u →
      AreEquivalentFamilies (E.w m) s u := fun {s u} h =>
    Relation.ReflTransGen.mono (fun _ c' ⟨_, h', hs⟩ => hs.imp_right fun hs =>
      ⟨c', hs, h'.isSmoothCircleIsotopy rfl⟩) s u
        (h.mono (singleton_subset_iff.2 (mem_range_self m)))
  rintro i (rfl | rfl) j (rfl | rfl)
  exacts [.refl, key hj, key hj.symm, .refl]

/-- **The sign of a replacement** is the same for finitely many upper systems. -/
theorem exists_sign_of_joined (hb : IsDiagramFamily E b) (hb' : IsDiagramFamily E b')
    (hj : MOV.SystemsJoined (range E.w) b b') {ι : Type*} [Finite ι]
    {a : ι → Fin E.d → Circle → E.Surface} (ha : ∀ i, IsDiagramFamily E (a i))
    (hx : ∀ i, CurveFamily.Crosses b (a i)) (hx' : ∀ i, CurveFamily.Crosses b' (a i))
    (hA : ∀ i, (withCircles hb (ha i) (hx i)).IsAdmissible)
    (hA' : ∀ i, (withCircles hb' (ha i) (hx' i)).IsAdmissible) :
    ∃ ε : ℤˣ, ∀ i, ChangesSigns δ E b b' (a i) ε := by
  rcases isEmpty_or_nonempty ι with _ | ⟨⟨i₀⟩⟩
  · exact ⟨1, fun i => isEmptyElim i⟩
  have := neBot_backgrounds (e := b) hk hb
  have h₁ : ∀ᶠ t in backgrounds E b, ∀ i, MOV.SystemsJoined (range E.w) b t ∧
      ∃ h : AreFamilies E ![t, b, a i], h.multi.IsAdmissible := eventually_all.2 fun i => by
    obtain ⟨h, hM⟩ := exists_areFamilies_pair hb (ha i) (hx i) (hA i)
    exact eventually_isAdmissible_cons h hM
  have h₂ : ∀ᶠ t in backgrounds E b, ∀ i, MOV.SystemsJoined (range E.w) b t ∧
      ∃ h : AreFamilies E ![t, b', a i], h.multi.IsAdmissible := eventually_all.2 fun i => by
    obtain ⟨h, hM⟩ := exists_areFamilies_pair hb' (ha i) (hx' i) (hA' i)
    exact eventually_isAdmissible_cons h hM
  obtain ⟨t, ht, ht'⟩ := (h₁.and h₂).exists
  obtain ⟨hbt, h, hM⟩ := ht i₀
  obtain ⟨-, h', hM'⟩ := ht' i₀
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  obtain ⟨ε₁, hε₁⟩ := exists_sign_of_areFamilies hδ hp hk (h.isDiagramFamily 0) hb
    (h.crosses 0 1 h01) (h.isAdmissible_withCircles hM h01) hbt.symm
  obtain ⟨ε₂, hε₂⟩ := exists_sign_of_areFamilies hδ hp hk (h'.isDiagramFamily 0) hb'
    (h'.crosses 0 1 h01) (h'.isAdmissible_withCircles hM' h01) (hbt.symm.trans hj)
  refine ⟨ε₂ * ε₁, fun i hb hb' ha hx hx' q r η => ?_⟩
  obtain ⟨h, hM⟩ := (ht i).2
  have hxt := h.crosses 0 2 (by decide)
  rw [hε₁ (a i) ⟨h, hM⟩ hb (h.isDiagramFamily 0) ha hx hxt q r η,
    hε₂ (a i) (ht' i).2 hb' (h.isDiagramFamily 0) ha hx' hxt q r (ε₂ * ε₁ * η), mul_assoc,
    ← mul_assoc ε₂ ε₂, Int.units_mul_self, one_mul]
  exact Iff.rfl

end FurtherNotions.KnotFloer
