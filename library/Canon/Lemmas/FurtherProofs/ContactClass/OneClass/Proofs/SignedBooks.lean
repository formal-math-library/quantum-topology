/-
Distinguished generators of books that reach the loops of another one have the same classes over the
integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.DistinguishedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedMarks
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.JoinedPages
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TwistedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.DualLoops
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.LoopEnd
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.ReachedLoops
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.LoopDiagram

/-!
# Books that reach the loops of another one

If an open book reaches the dual loops of another one, by thinner strips, half twists and isotopies
that fix the basepoint, then the windows at the middles of the strips of both books are joined at
almost every small height.  So the distinguished generators of both have the same classes over the
integers.

## Main results

* `FurtherProofs.ContactClass.IsStripBook.exists_joinsWindows_thin`: thinner strips.
* `FurtherProofs.ContactClass.IsStripBook.exists_keepsClasses`: books that reach the loops.
-/

open Set Function Filter Topology ContactClass FarFloer.Contact FloerAnalysis HeegaardFloer
open Manifold3 OrderDual FloerTheory.AbsoluteGrading
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace FurtherProofs.ContactClass

open IsContactDiagram (IsPageTurn)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}
  {n n' d d' : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M n'} {T : Knot.Tube L}
  {T' : Knot.Tube L'} {π π' : M → ℂ} {δ δ' : ℝ} {F : Fin d → ℝ × ℝ → M} {F' : Fin d' → ℝ × ℝ → M}
  {g : Fin d' → ℝ → M} {s : Manifold.VectorFieldClass (𝓡 3) M}

omit [T2Space M] [CompactSpace M] [ConnectedSpace M] in
/-- Half twists keep the middles of the old strips. -/
theorem HalfTwists.stripMiddles_eq {c : ℝ} (h : HalfTwists o w T π δ F T' π' δ' F')
    (hc : |c| < 1 / 4) {k : Fin d} {l : Fin d'} (hkl : (l : ℕ) = k) :
    stripMiddles F' c l = stripMiddles F c k := by
  induction h with
  | refl T ρ δ F => rw [Fin.ext hkl]
  | head h _ _ _ _ ih => exact (ih (k := k.castSucc) hkl).trans (congrFun (h.stripMiddles_eq hc) k)

/-- **Thin strips.** The windows at the middles of strips are joined to those of thin strips. -/
theorem IsStripBook.exists_joinsWindows_thin (hB : IsStripBook o T π δ F) (hw : w ∈ openPage L π)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) {ε : ℝ} (hε : ε ∈ Ioc (0 : ℝ) 1) :
    ∃ η > 0, ∀ c : ℝ, |c| < η → ∀ {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L π H → IsPageTurn L π H' → IsBookGenerator T π δ F H c v.diagram x →
        IsBookGenerator T π δ (fun k p => F k (p.1, ε * p.2)) H' c v'.diagram x' →
          JoinsWindows (windows (stripMiddles F c) v)
            (windows (stripMiddles (fun k p => F k (p.1, ε * p.2)) c) v') := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact ⟨1, one_pos, fun c _ v v' _ _ _ _ _ _ _ _ => joinsWindows_of_isEmpty _ _ v v'⟩
  have : Nonempty (Fin d) := Fin.pos_iff_nonempty.1 hd
  obtain ⟨Q, a, hQ⟩ := hB.exists_isPageCut
  obtain ⟨g, hg⟩ := exists_isDualLoops o hB.isOpenBook hB.apply_tube hB.isStripSystem hQ (w := w)
    ⟨hw, fun h => (mem_iUnion.1 h).elim hwF⟩
  have hg' : IsDualLoops π L (fun k p => F k (p.1, ε * p.2)) w g :=
    { hg with
      eq_of_mem_strip := fun i k u hu p hp e =>
        hg.eq_of_mem_strip i k u hu (p.1, ε * p.2) ⟨hp.1, by
          constructor <;> nlinarith [hp.2.1, hp.2.2, hε.1, hε.2]⟩ e
      exists_crossing := fun i => by
        obtain ⟨c, hc, h⟩ := hg.exists_crossing i
        refine ⟨c / ε, div_pos hc hε.1, h.mono fun u hu => hu.trans ?_⟩
        rw [← mul_assoc, mul_div_cancel₀ _ hε.1.ne'] }
  obtain ⟨V, -, -, hV⟩ := exists_turningField hB.isOpenBook.1 hB.apply_tube
  have hpos : ∀ x ∉ ⋃ i, range (L i),
      0 < (conj (π x) * (show ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x (V x))).im := fun x hx => by
    rw [hV x hx, mul_left_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
      (hB.isOpenBook.1 x hx).2.1]
    simp
  obtain ⟨η, hη, h⟩ := hB.exists_related_of_loops hd (hB.thin hε.1 hε.2) hg'
    (fun k u _ => hg.mem_page k u) injective_id hg.eq_of_mem_strip (fun i => by
      obtain ⟨c, hc, h⟩ := hg.exists_crossing i
      have h1 : Tendsto (fun u : ℝ => u - 1 / 2) (𝓝 (1 / 2)) (𝓝 0) := by
        simpa using (continuous_sub_right (1 / 2 : ℝ)).tendsto (1 / 2)
      refine ⟨1 / 2, by norm_num, fun u => c * (u - 1 / 2), .of_forall fun u => by fun_prop,
        by simp, by simpa using hc, (h1.eventually h).mono fun u hu => ?_⟩
      simpa using hu) (fun x hx => by
      obtain ⟨i, u, -, rfl⟩ := mem_iUnion.1 hx
      exact ⟨V _, hpos _ (hg.mem_page i u).2, hpos _ (hg.mem_page i u).2⟩) (s := s)
  exact ⟨η, hη, fun c hc v v' H H' x x' hH hH' hx hx' =>
    h c hc followsMarks_joinsWindows hH hH' hx hx'⟩

/-- **Books that reach the loops of another one.**  At almost every small height the distinguished
generators of both books have the same classes over the integers. -/
theorem IsStripBook.exists_keepsClasses (hB : IsStripBook o T π δ F)
    (hα : IsSupportingOpenBook o α L π) (hw : w ∈ openPage L π)
    (hwF : ∀ i, w ∉ F i '' (Icc 0 1 ×ˢ Icc (-1) 1)) (hd' : 0 < d') (hB' : IsStripBook o T' π' δ' F')
    (hg : IsDualLoops π' L' F' w g) (h : ReachesLoops o T π δ F w π' g) :
    ∃ η > 0, ∀ᵐ c : ℝ, |c| < η → ∀ {v v' : FloerVertex (reversedBased o w) Flavour.hat s}
      {H H' : ℝ → M ≃ₜ M} {x : v.diagram.Generator} {x' : v'.diagram.Generator},
      IsPageTurn L π H → IsPageTurn L' π' H' → IsBookGenerator T π δ F H c v.diagram x →
        IsBookGenerator T' π' δ' F' H' c v'.diagram x' → x ∈ v.diagram.spinGenerators s →
          KeepsClasses v x v' x' ∧ KeepsClasses v' x' v x := by
  have : Nonempty (Fin d') := Fin.pos_iff_nonempty.1 hd'
  obtain ⟨ε, ψ, i, hε, hψ, hψw, ⟨χ, n₁, d₁, L₁, T₁, ρ₁, δ₁, F₁, j, hχ, hχw, hB₁, hw₁, hwF₁, htwists,
    hj, hnum, hpage₁, hstrip, hcross, hdir⟩, hi⟩ := h
  have hBε := hB.thin hε.1 hε.2
  have hwFε : ∀ k, w ∉ (fun p : ℝ × ℝ => F k (p.1, ε * p.2)) '' (Icc 0 1 ×ˢ Icc (-1) 1) := by
    rintro k ⟨p, hp, he⟩
    exact hwF k ⟨(p.1, ε * p.2), ⟨hp.1, by constructor <;> nlinarith [hp.2.1, hp.2.2, hε.1, hε.2]⟩,
      he⟩
  -- the second book is moved along
  have hΦ := isotopy_trans hψ hχ
  have hΦw : ∀ t, (ψ t).trans (χ t) w = w := fun t => (congrArg (χ t) (hψw t)).trans (hχw t)
  have hB₂ := hB'.mapDiffeo ((ψ 1).trans (χ 1)) (o.preserves_of_diffeomorph_family
    (fun t => (ψ t).trans (χ t)) hΦ.1 hΦ.2.1 1)
  have hg₂ := hg.mapDiffeo ((ψ 1).trans (χ 1))
  rw [hΦw 1] at hg₂
  obtain ⟨η₁, hη₁, h₁⟩ := hB.exists_joinsWindows_thin hw hwF hε (s := s)
  obtain ⟨η₂, hη₂, h₂⟩ := hB₁.exists_related_of_loops hd' hB₂ hg₂ hpage₁ hj hstrip hcross
    (fun x hx => by
      obtain ⟨k, u, hu, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨y, h1, h2⟩ := hdir k u hu
      obtain ⟨h3, h4⟩ := hg₂.mem_page k u
      exact ⟨y, h2, h1.trans_eq (rate_neg_im (hB₂.isOpenBook.1 _ h4).1 h3 _)⟩) (s := s)
  refine ⟨min η₁ (min η₂ (1 / 4)), by positivity, ?_⟩
  have ht := HalfTwists.joinsWindows (o := o) (w := w)
    (fun Q G => followsPage_joinsWindows (X := reversedBased o w) (Q := Q) (G := G))
    (fun v v' W W' => joinsWindows_of_isEmpty (X := reversedBased o w) W W' v v') htwists hBε hw
  filter_upwards [ht, hBε.ae_exists_turn_vertex hw hwFε, hB₁.ae_exists_turn_vertex hw₁ hwF₁]
    with c hc hcε hc₁ hcη v v' H H' x x' hH hH' hx hx'
  obtain ⟨hc1, hc2⟩ := lt_min_iff.1 hcη
  obtain ⟨hc2, hc4⟩ := lt_min_iff.1 hc2
  intro hs
  obtain ⟨vε, Hε, xε, hHε, hxε⟩ := hcε hc4 s
  obtain ⟨v₁, H₁, x₁, hH₁, hx₁⟩ := hc₁ hc4 s
  have hone : ∀ {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L} {π : M → ℂ} {δ : ℝ}
      {F : Fin d → ℝ × ℝ → M} {v : FloerVertex (reversedBased o w) Flavour.hat s} {H : ℝ → M ≃ₜ M}
      {x : v.diagram.Generator}, IsPageTurn L π H → IsBookGenerator T π δ F H c v.diagram x →
        meeting v.diagram (stripMiddles F c) = {x} := fun hH hx =>
    hx.meeting_eq hH hc4 (j := id) (by simp) (fun i hi => absurd ⟨i, rfl⟩ hi) fun i hi =>
      absurd ⟨i, rfl⟩ hi
  -- the distinguished generators span
  have hspan := spansWindows_of_isContactDiagram (hx.isContactDiagram hα hH) hs (hone hH hx)
  have J₁ := h₁ c hc1 hH hHε hx hxε
  have hspanε := J₁.spansWindows (j := id) hspan hx.mem_meeting (hone hHε hxε).subset
  obtain ⟨J₂, hspan₁⟩ := hc hc4 hHε hH₁ hxε hx₁
  replace hspan₁ := hspan₁ id hspanε
  -- the loops lie in the page of the book after the half twists
  obtain ⟨e, hse, H₂, he, hie, hH₂, hx₂⟩ := exists_isBookGenerator_push hΦ hΦw v' hH' hx'
  have hR := followsMarks_joinsWindows (X := reversedBased o w) (s := s) (κ := Fin d')
  have J₃ := hR.push v' (fun k => F' k (crossTime c, stripHeight c)) e hse hie
  rw [he] at J₃
  replace J₃ : JoinsWindows (windows (stripMiddles (F₁ ∘ j) c) v₁)
    (windows (stripMiddles F' c) v') := hR.trans (h₂ c hc2 hR hH₁ hH₂ hx₁ hx₂) (hR.symm J₃)
  have hmid : stripMiddles (F₁ ∘ j) c ∘ i = stripMiddles (fun k p => F k (p.1, ε * p.2)) c :=
    funext fun k => htwists.stripMiddles_eq hc4 <| by
      obtain ⟨u, hu, h⟩ := hi k
      exact hnum _ k u hu ⟨(1 / 2, 0), by norm_num, by simp [h]⟩
  have hspan₂ : SpansWindows (stripMiddles (F₁ ∘ j) c ∘ i) v₁ x₁ := by
    rw [hmid]
    exact hspan₁
  have hspan' := J₃.spansWindows (j := i) hspan₂ (fun k => hx₁.mem_meeting (j k))
    (hone hH' hx').subset
  have J₄ := J₃.comp i
  rw [hmid] at J₄
  have J := J₁.trans (J₂.trans J₄)
  exact ⟨J.keepsClasses hspan hspan', J.symm.keepsClasses hspan' hspan⟩

end FurtherProofs.ContactClass
