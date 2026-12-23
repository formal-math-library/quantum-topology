/-
Closed tangles whose marked words have one morphism have isotopic links.
-/
import Canon.Lemmas.Tangle.ClosedLinkIsotopy
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.MorseBridge
import Canon.Lemmas.Tangle.Ribbon.MarkedWordClass
import Canon.Lemmas.Tangle.Ribbon.StackingTangles
import Canon.Lemmas.Tangle.WordExamples

/-!
# Isotopy of closed tangles from their marked words

Two closed tangles whose diagrams, read with marks, give one morphism of the presented ribbon
category are, with the framings that the marks prescribe, one class of framed tangles.  So their
links are isotopic after a renumbering of the components, and the renumbering keeps the
framings: the blackboard numbers plus the sums of the multiplicities of the marks.

## Main statements

* `Kontsevich.Plat.exists_perm_of_freeEndIsotopic`: framed isotopic tangles without arcs.
* `Kontsevich.Plat.exists_perm_of_ofWord_eq`: closed tangles with one morphism.
-/

open Set Autonomous.WordCat TangleB
open scoped Manifold ContDiff

namespace TangleB

variable {a c : ℕ}

/-- A rescaling of the box moves the link of the closed components by an isotopy. -/
theorem IsRescaling.isotopicB_circleLink {T T' : TangleB a c} (h : T.IsRescaling T') :
    T.circleLink.IsotopicB T'.circleLink := by
  obtain ⟨f, g, hf, hg, -, -, -, -, -, hcirc⟩ := h
  have hσ := fun u => (⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩ :
    0 ≤ Real.smoothTransition u ∧ Real.smoothTransition u ≤ 1)
  -- the interpolation of the rescaling
  let m : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun u p =>
    (p.1 + Real.smoothTransition u * (f p.1 - p.1), p.2.1,
      p.2.2 + Real.smoothTransition u * (g p.2.2 - p.2.2))
  have hm : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => m q.1 q.2 := by
    have hs : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => Real.smoothTransition q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hx : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.1 := contDiff_fst.comp contDiff_snd
    have hz : ContDiff ℝ ∞ fun q : ℝ × (ℝ × ℝ × ℝ) => q.2.2.2 :=
      (contDiff_snd.comp contDiff_snd).comp contDiff_snd
    exact (hx.add (hs.mul ((hf.contDiff.comp hx).sub hx))).prodMk
      (((contDiff_fst.comp contDiff_snd).comp contDiff_snd).prodMk
        (hz.add (hs.mul ((hg.contDiff.comp hz).sub hz))))
  have hm1 : ∀ u, ContDiff ℝ ∞ (m u) := fun u => hm.comp (contDiff_const.prodMk contDiff_id)
  have hinj : ∀ u, Function.Injective (m u) := by
    intro u p q hpq
    simp only [m, Prod.mk.injEq] at hpq
    obtain ⟨hx, hy, hz⟩ := hpq
    have hF := hf.lerp_id (hσ u).1 (hσ u).2
    have hG := hg.lerp_id (hσ u).1 (hσ u).2
    exact Prod.ext ((strictMono_of_deriv_pos hF.2.1).injective hx)
      (Prod.ext hy ((strictMono_of_deriv_pos hG.2.1).injective hz))
  have hd : ∀ u (j : Fin c) t, deriv (fun s => m u (T.circleLink j s)) t ≠ 0 := by
    intro u j t h0
    refine T.circleLink.deriv_ne_zero j t ?_
    have hc : HasDerivAt (T.circleLink j) (deriv (T.circleLink j) t) t :=
      (((T.circleLink.contDiff j).differentiable (by simp)) t).hasDerivAt
    have hF := (hf.lerp_id (hσ u).1 (hσ u).2)
    have hG := (hg.lerp_id (hσ u).1 (hσ u).2)
    have hx : HasDerivAt (fun s => (T.circleLink j s).1) (deriv (T.circleLink j) t).1 t :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc
    have hyz : HasDerivAt (fun s => (T.circleLink j s).2) (deriv (T.circleLink j) t).2 t :=
      (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt t hc
    have h2 : HasDerivAt (fun s => (T.circleLink j s).2.1) (deriv (T.circleLink j) t).2.1 t :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    have hz : HasDerivAt (fun s => (T.circleLink j s).2.2) (deriv (T.circleLink j) t).2.2 t :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t hyz
    have h1 := (hF.1.differentiable (by simp) _).hasDerivAt.comp t hx
    have h3 := (hG.1.differentiable (by simp) _).hasDerivAt.comp t hz
    have := (h1.prodMk (h2.prodMk h3)).deriv
    have e : (fun s => m u (T.circleLink j s)) = fun s =>
        ((fun x => x + Real.smoothTransition u * (f x - x)) (T.circleLink j s).1,
          (T.circleLink j s).2.1,
          (fun x => x + Real.smoothTransition u * (g x - x)) (T.circleLink j s).2.2) := rfl
    rw [e] at h0
    replace h0 := this.symm.trans h0
    simp only [Prod.mk_eq_zero, mul_eq_zero, (hF.2.1 _).ne', (hG.2.1 _).ne', false_or] at h0
    exact Prod.ext h0.1 (Prod.ext h0.2.1 h0.2.2)
  refine ⟨fun u => Knot.Link.ofContDiff (fun j t => m u (T.circleLink j t))
    (fun j => (hm1 u).comp (T.circleLink.contDiff j))
    (fun j t => by simp only [T.circleLink.periodic j t]) (hd u)
    (fun i j s t e => T.circleLink.injective (hinj u e)), fun j => ?_, ?_, ?_⟩
  · rw [Knot.Link.contMDiff_prod_iff_contDiff]
    exact hm.comp (contDiff_fst.prodMk ((T.circleLink.contDiff j).comp contDiff_snd))
  · refine Knot.Link.ext fun j t => ?_
    show m 0 (T.circleLink j t) = T.circleLink j t
    simp [m]
  · refine Knot.Link.ext fun j t => ?_
    show m 1 (T.circleLink j t) = T'.circleLink j t
    rw [TangleB.circleLink_apply, TangleB.circleLink_apply, hcirc]
    simp [m]

/-- A change of parametrisation moves the link of the closed components, renumbered by the
permutation of the components, by an isotopy. -/
theorem IsReparamVia.isotopicB_reindex_circleLink {T T' : TangleB a c}
    {σ : Equiv.Perm (Fin a)} {τ : Equiv.Perm (Fin c)} {φ : Fin a → ℝ → ℝ} {ψ : Fin c → ℝ → ℝ}
    (h : T.IsReparamVia T' σ τ φ ψ) :
    (T.circleLink.reindex τ.symm).IsotopicB T'.circleLink := by
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine Knot.Link.isotopic_of_reparam
    (fun i t => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi))) (fun i => ?_) (fun i t => ?_)
    (fun i t => ?_) (fun i t => ?_)
  · exact contDiff_const.mul ((h.2.2.2 (τ.symm i)).1.1.comp (contDiff_id.div_const _))
  · have hd : HasDerivAt (fun s : ℝ => s / (2 * Real.pi)) (1 / (2 * Real.pi)) t := by
      simpa using (hasDerivAt_id t).div_const (2 * Real.pi)
    have hψ : HasDerivAt (ψ (τ.symm i)) (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)))
        (t / (2 * Real.pi)) :=
      ((h.2.2.2 (τ.symm i)).1.1.differentiable (by simp)).differentiableAt.hasDerivAt
    have h1 : HasDerivAt (fun t : ℝ => 2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)))
        (2 * Real.pi * (deriv (ψ (τ.symm i)) (t / (2 * Real.pi)) * (1 / (2 * Real.pi)))) t :=
      (hψ.comp t hd).const_mul _
    rw [h1.deriv]
    have := (h.2.2.2 (τ.symm i)).1.2.1 (t / (2 * Real.pi))
    positivity
  · show 2 * Real.pi * ψ (τ.symm i) ((t + 2 * Real.pi) / (2 * Real.pi)) = _
    rw [show (t + 2 * Real.pi) / (2 * Real.pi) = t / (2 * Real.pi) + 1 by field_simp,
      (h.2.2.2 (τ.symm i)).2.1]
    ring
  · show T'.circle i (t / (2 * Real.pi)) =
      T.circle (τ.symm i) (2 * Real.pi * ψ (τ.symm i) (t / (2 * Real.pi)) / (2 * Real.pi))
    have h1 := (h.2.2.2 (τ.symm i)).2.2 (t / (2 * Real.pi))
    rw [Equiv.apply_symm_apply] at h1
    rw [h1]
    congr 1
    field_simp

end TangleB

namespace Kontsevich

namespace Plat

variable {c : ℕ}

/-- Framed tangles that are isotopic with free ends have, after one renumbering of the closed
components, the same self-linking numbers and isotopic links of closed components. -/
theorem exists_perm_of_freeEndIsotopic {a : ℕ} {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') :
    ∃ τ : Equiv.Perm (Fin c), (∀ j, T'.selfLinking (τ j) = T.selfLinking j) ∧
      (T.toTangleB.circleLink.reindex τ.symm).IsotopicB T'.toTangleB.circleLink := by
  obtain ⟨T₁, hT₁, F, hF, ⟨σ₀, τ₀, φ₀, ψ₀, h0, hA0, hC0⟩, ⟨σ₁, τ₁, φ₁, ψ₁, h1, hA1, hC1⟩⟩ := h
  refine ⟨τ₀.trans τ₁, fun j => ?_, ?_⟩
  · rw [Equiv.trans_apply, FramedTangleB.selfLinking_eq_of_isReparamVia h1 hC1,
      hF.selfLinking_eq (τ₀ j) 1 0, FramedTangleB.selfLinking_eq_of_isReparamVia h0 hC0,
      hT₁.selfLinking_eq]
  · obtain ⟨f, g, hV, -, -⟩ := hT₁
    have e1 := (TangleB.IsRescaling.isotopicB_circleLink ⟨f, g, hV⟩).reindex τ₀.symm
    have e2 := (e1.trans h0.isotopicB_reindex_circleLink).trans hF.1.isotopic_circleLink
    have e3 := (e2.reindex τ₁.symm).trans h1.isotopicB_reindex_circleLink
    rw [Knot.Link.reindex_reindex] at e3
    exact e3

/-- **Closed tangles with one morphism.** If the diagrams of two closed tangles, read with marks,
give one morphism of the presented ribbon category, then after a renumbering of the components
the links are isotopic and the blackboard numbers plus the sums of the multiplicities agree. -/
theorem exists_perm_of_ofWord_eq {T T' : TangleB 0 c} {M M' : List (Mark 0 c)}
    {W W' : List (Slab RibbonCat.sig)} (hM : M.Nodup) (hM' : M'.Nodup)
    (hW : T.IsWordIn 0 T.width 0 T.height M W) (hW' : T'.IsWordIn 0 T'.width 0 T'.height M' W')
    (hp : IsPath [] W []) (hp' : IsPath [] W' [])
    (e : RibbonCat.ofWord W hp = RibbonCat.ofWord W' hp') :
    ∃ τ : Equiv.Perm (Fin c),
      (∀ j, boardNumber T' (Sum.inr (τ j)) + (markSum M' (Sum.inr (τ j)) : ℝ) =
        boardNumber T (Sum.inr j) + (markSum M (Sum.inr j) : ℝ)) ∧
      (T.circleLink.reindex τ.symm).IsotopicB T'.circleLink := by
  have himm : ∀ {S : TangleB 0 c} {N : List (Mark 0 c)} {V : List (Slab RibbonCat.sig)},
      N.Nodup → S.IsWordIn 0 S.width 0 S.height N V → S.IsProjImmersed := by
    intro S N V hN hV
    obtain ⟨w₀, hw₀⟩ := hV.exists_isMorseWord hN
    exact fun j hj => hw₀.proj_ne_zero hj
  -- the framed tangles of the marks are members of the classes of the words
  have key : ∀ {S : TangleB 0 c} {N : List (Mark 0 c)} {V : List (Slab RibbonCat.sig)},
      N.Nodup → S.IsWordIn 0 S.width 0 S.height N V → ∀ hp : IsPath [] V [],
      ∃ F : FramedTangleB 0 c, F.toTangleB = S ∧
        (∀ j, F.selfLinking j = boardNumber S (Sum.inr j) + markSum N (Sum.inr j)) ∧
        (FramedHom.stacking.wordClass V hp).IsClassOf F := by
    intro S N V hN hV hp
    have hi := himm hN hV
    obtain ⟨harc, hcircle⟩ := (isProjImmersed_iff _).1 hi
    let F := FramedTangleB.markFrame S harc hcircle N (ρ := 1 / 4) (by norm_num) (by norm_num)
      fun m _ i => i.elim0
    have hF : F.toTangleB = S := FramedTangleB.markFrame_toTangle _ _ _ _ _ _ _
    have hsl : ∀ j, F.selfLinking j = boardNumber S (Sum.inr j) + markSum N (Sum.inr j) := by
      intro j
      rw [FramedTangleB.selfLinking_markFrame, boardNumber_of_isProjImmersed hi]
      rfl
    refine ⟨F, hF, hsl, ?_⟩
    have hbot : F.botWord = [] := TangleB.faceWord_of_no_arcs _ false
    have htop : F.topWord = [] := TangleB.faceWord_of_no_arcs _ true
    have hp0 : IsPath F.botWord V F.topWord := by rwa [hbot, htop]
    have hcl : (FramedHom.stacking.wordClass V hp0).IsClassOf F :=
      FramedHom.Stacking.isClassOf_wordClass FramedHom.stacking
        (T := F) (fun i => i.elim0) hN (fun m _ => by
          rcases m.comp with i | j
          · exact i.elim0
          · exact mem_univ _)
        (by rw [hF]; exact hV) (fun i => i.elim0) (by rw [hF]; exact hsl) hp0
    have hcast : ∀ {v v' w w' : List Bool} (hv : v = v') (hw : w = w') (h : IsPath v V w)
        (h' : IsPath v' V w'), (FramedHom.stacking.wordClass V h).IsClassOf F →
        (FramedHom.stacking.wordClass V h').IsClassOf F := by
      rintro v _ w _ rfl rfl h h' hc
      exact hc
    exact hcast hbot htop hp0 hp hcl
  obtain ⟨F, hF, hsl, hc⟩ := key hM hW hp
  obtain ⟨F', hF', hsl', hc'⟩ := key hM' hW' hp'
  have hcls : FramedHom.stacking.wordClass W hp = FramedHom.stacking.wordClass W' hp' :=
    ((FramedHom.stacking.real_ofWord W hp).symm.trans (congrArg _ e)).trans
      (FramedHom.stacking.real_ofWord W' hp')
  rw [← hcls] at hc'
  obtain ⟨τ, hτ, hiso⟩ := exists_perm_of_freeEndIsotopic (hc.freeEndIsotopic hc')
  refine ⟨τ, fun j => ?_, by rwa [hF, hF'] at hiso⟩
  rw [← hsl, ← hsl']
  exact hτ j

end Plat

end Kontsevich
