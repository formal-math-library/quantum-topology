/-
The classes of overtwisted contact diagrams vanish over the integers.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Fingers.Proofs.InitialState
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.TwistedWindows
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.Proofs.StripClasses
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.Proofs.Chain

/-!
# Null generators over the integers

A generator is null if its class over the integers is zero for every system of orientations.  Moves
that join windows about two generators carry this property along, and a generator is null if they
lead to windows without a generator.  So the distinguished generator of an open book with a null
knot in its page is null, and half twists lead from every contact diagram of an overtwisted contact
structure to such a book.

## Main definitions

* `FurtherProofs.ContactClass.IsNullGenerator n x`: the classes of the generator are zero.

## Main results

* `FurtherProofs.ContactClass.HasNullKnot.ae_isNullGenerator`: null knots in a page.
* `FurtherProofs.ContactClass.isNullGenerator_of_isOvertwisted`: overtwisted structures.
-/

open Set FarFloer.Contact FloerAnalysis FloerAnalysis.Contact HeegaardFloer Manifold3 OrderDual
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Vertices

variable {X : BasedThreeManifold} {s : X.SpinClass} {n n' : FloerVertex X Flavour.hat s}
  {x : n.diagram.Generator} {x' : n'.diagram.Generator} {κ : Type*} {W W' : κ → Set X.carrier}

/-- The generator `x` is *null* over the integers at the vertex `n`: if it lies in the structure of
the vertex, its class is zero for every system of orientations. -/
def IsNullGenerator (n : FloerVertex X Flavour.hat s) (x : n.diagram.Generator) : Prop :=
  ∀ (hx : x ∈ n.diagram.spinGenerators s) (o : n.diagram.Orientations)
    (a : n.diagram.integralHomology o n.path Flavour.hat (n.diagram.spinGenerators s)),
    IsGeneratorClass (⟨x, hx⟩ : n.diagram.spinGenerators s) a → a = 0

/-- Generators that span the homology on joined windows are null together. -/
theorem JoinsWindows.isNullGenerator (h : JoinsWindows (windows W n) (windows W' n'))
    (hx : SpansWindows W n x) (hx' : SpansWindows W' n' x') (h0 : IsNullGenerator n' x') :
    IsNullGenerator n x := fun _ o a ha => by
  obtain ⟨_, hx⟩ := hx
  obtain ⟨hs', hx'⟩ := hx'
  obtain ⟨o', e, -, hT⟩ := h.1 o
  obtain ⟨a', ha'⟩ := exists_hasClass (hx' o').mem.2
  have h2 := h0 hs' o' a' ha'
  refine (map_eq_zero_iff e e.injective).1 ?_
  rcases hT.eq_or_eq_neg (hx o) (hx' o') ha ha' with h1 | h1
  · exact h1.trans h2
  · exact h1.trans ((congrArg Neg.neg h2).trans neg_zero)

/-- A generator is null if its windows are joined to windows without a generator. -/
theorem JoinsWindows.isNullGenerator_of_eq_empty (h : JoinsWindows (windows W n) (windows W' n'))
    (hx : x ∈ meeting n.diagram W) (hW' : meeting n'.diagram W' = ∅) : IsNullGenerator n x :=
  fun hs o a ha => by
  obtain ⟨o', e, -, ρ, -, hρ⟩ := h.1 o
  have hcl : HasClass (hatChain (⟨x, hs⟩ : n.diagram.spinGenerators s)) a := ha
  obtain ⟨w, hw⟩ := (hρ (toDual univ)).1 (hatChain ⟨x, hs⟩)
    ⟨Finsupp.single_mem_supported ℤ 1 fun k => hx k, hcl.cycle⟩
  obtain ⟨-, hwT, -, hc⟩ := (hρ _).2.2 _ w hw
  have hw0 : w = 0 := by
    ext p
    by_contra hp
    have h1 := hwT.1 (Finsupp.mem_support_iff.2 hp)
    exact hW'.subset (show p.1.1 ∈ meeting n'.diagram W' from fun k => h1 ⟨k, trivial⟩)
  subst hw0
  exact (map_eq_zero_iff e e.injective).1 (((hc a).1 hcl).unique hasClass_zero)

end Vertices

open IsContactDiagram (IsPageTurn arc)

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {w : M}

/-- **Null knots in a page.**  At almost every height the distinguished generators of an open book
with a null knot in its page are null. -/
theorem HasNullKnot.ae_isNullGenerator {n d : ℕ} {L : Knot.Link (𝓡 3) M n} {T : Knot.Tube L}
    {ρ : M → ℂ} {δ : ℝ} {F : Fin d → ℝ × ℝ → M} (h : HasNullKnot o T ρ δ F w) :
    ∀ᵐ c : ℝ, |c| < 1 / 4 → ∀ (s : Manifold.VectorFieldClass (𝓡 3) M)
      (v : FloerVertex (reversedBased o w) Flavour.hat s) (H : ℝ → M ≃ₜ M)
      (x : v.diagram.Generator),
      IsPageTurn L ρ H → IsBookGenerator T ρ δ F H c v.diagram x → IsNullGenerator v x := by
  filter_upwards [h.ae_exists_related] with c hc hc4 s v H x hH hx
  obtain ⟨v', Q, G, hxG, hm, hR⟩ := hc hc4 s v H x hH hx
  exact (hR _ followsPage_joinsWindows).isNullGenerator_of_eq_empty hxG hm

variable {s : Manifold.VectorFieldClass (𝓡 3) M}
  {v v' : FloerVertex (reversedBased o w) Flavour.hat s} {x : v.diagram.Generator}
  {x' : v'.diagram.Generator}

/-- The distinguished generator of a contact diagram is null if joined windows single out it and a
null generator. -/
theorem JoinsWindows.isNullGenerator_of_isContactDiagram {κ : Type*} {W W' : κ → Set M}
    (h : JoinsWindows (windows W v) (windows W' v')) (hx : IsContactDiagram o α v.diagram x)
    (hW : meeting v.diagram W = {x}) (hW' : meeting v'.diagram W' = {x'})
    (h0 : IsNullGenerator v' x') : IsNullGenerator v x := fun hs => by
  have h1 := spansWindows_of_isContactDiagram hx hs hW
  exact h.isNullGenerator h1 (h.spansWindows (j := id) h1 (hW.superset rfl) hW'.subset) h0 hs

/-- **Strips near the arcs** of a contact diagram: if the distinguished generator of a diagram of
these strips at a small height is null, so is that of the contact diagram. -/
theorem IsContactBook.exists_isNullGenerator {n : ℕ} {L : Knot.Link (𝓡 3) M n} {π : M → ℂ}
    {H : ℝ → M ≃ₜ M} {F : Fin (v.diagram.genus + 1 - 1) → ℝ × ℝ → M}
    (h : IsContactBook L π H v.diagram F) (hx : IsContactDiagram o α v.diagram x) {T : Knot.Tube L}
    (hT : T.PreservesOrientation o)
    (hπ : ∀ i t (z : ℂ), z ≠ 0 → π (T i (t, z)) = z / (‖z‖ : ℂ))
    (hxF : SymmetricProductSpace.mk (fun i => stripMap v.diagram.inclusion (F i) (1 / 2)) = x.1)
    {U : Set M} (hU : IsOpen U) (hFU : ∀ i, arc (F i) ⊆ U) :
    ∃ (δ : ℝ) (E : Fin (v.diagram.genus + 1 - 1) → ℝ × ℝ → M), IsStripBook o T π δ E ∧
      (∀ i, E i '' (Icc 0 1 ×ˢ Icc (-1) 1) ⊆ U) ∧ ∃ η > 0, ∀ c : ℝ, |c| < η →
        ∀ (v₁ : FloerVertex (reversedBased o w) Flavour.hat s) (H₁ : ℝ → M ≃ₜ M)
          (x₁ : v₁.diagram.Generator), IsPageTurn L π H₁ →
            IsBookGenerator T π δ E H₁ c v₁.diagram x₁ → IsNullGenerator v₁ x₁ →
              IsNullGenerator v x := by
  rcases Nat.eq_zero_or_pos v.diagram.genus with hg | hg
  · -- without circles there is one generator
    obtain ⟨δ, E, hE, hEU, hdisc, -⟩ := h.exists_nearStrips hT hπ hU hFU
    refine ⟨δ, E, isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc, hEU, 1, one_pos,
      fun c _ v₁ H₁ x₁ _ hx₁ => ?_⟩
    have hW : ∀ {u : FloerVertex (reversedBased o w) Flavour.hat s} (y : u.diagram.Generator),
        u.diagram.genus = 0 → meeting u.diagram (isEmptyElim : Empty → Set M) = {y} := fun y hu =>
      Subset.antisymm (fun z _ => eq_of_genus_eq_zero hu z y) fun _ _ k => k.elim
    exact (joinsWindows_of_isEmpty _ _ v v₁).isNullGenerator_of_isContactDiagram hx (hW x hg)
      (hW x₁ (hx₁.genus_eq.trans hg))
  · obtain ⟨δ, E, η, Z, Ψ, hE, hEU, hdisc, hη, hΨ, hd, hZ, hs, hc, hp, hxZ, hcl⟩ :=
      h.exists_isFramed hg hT hπ hxF hU hFU
    refine ⟨δ, E, isStripBook_of_disc h.pos h.isOpenBook hT hπ hE hdisc, hEU, η, hη,
      fun c hc' v₁ H₁ x₁ hH₁ hx₁ => ?_⟩
    have h1 := hcl c hc' H₁ v₁.diagram x₁ hH₁ hx₁
    have hb : v₁.diagram.lowerBody = v.diagram.lowerBody := by
      obtain ⟨e, p, hD, -⟩ := hx₁
      exact hD.lowerBody_eq.trans h.lowerBody_eq.symm
    have hpre : ∀ c : Circle → v.diagram.Surface,
        v.diagram.inclusion ⁻¹' range (v.diagram.inclusion ∘ c) = range c := fun c => by
      rw [range_comp,
        preimage_image_eq _ v.diagram.isDiagram.complexStructure.isEmbedding.injective]
    exact (joinsWindows_of_followsFreely hg hb hΨ hd hZ hs hc hp
      (by simpa only [hpre] using hxZ.lower) (by simpa only [hpre] using hxZ.upper) h1.lower
      h1.upper).isNullGenerator_of_isContactDiagram hx hxZ.meeting_eq h1.meeting_eq

/-- **Contact generators of overtwisted structures** are null over the integers. -/
theorem isNullGenerator_of_isOvertwisted (hot : IsOvertwisted α)
    (hx : IsContactDiagram o α v.diagram x) : IsNullGenerator v x := by
  obtain ⟨n, L, π, H, F, hL, hπ, h, hxF⟩ := exists_isContactBook hx
  obtain ⟨-, -, T, hT, hπT⟩ := hL.2.1
  have hw := h.basepoint_mem
  rw [v.inclusion_basepoint] at hw
  -- a threaded knot off the arcs
  have hF : ∀ i, IsCompact (arc (F i)) := fun i =>
    isCompact_Icc.image_of_continuousOn ((h.isArcBasis.1 i).1.comp (by fun_prop)
      fun t ht => ⟨ht, by norm_num⟩)
  have hFL : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, F i (t, 0) ∈ L.carrier → t = 0 ∨ t = 1 := fun i t ht hq => by
    by_contra! h1
    exact ((h.isArcBasis.1 i).2.2.1 (mem_image_of_mem (F i)
      (show (t, (0 : ℝ)) ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 from
        ⟨⟨ht.1.lt_of_ne' h1.1, ht.2.lt_of_ne h1.2⟩, by norm_num⟩))).2 hq
  obtain ⟨K, a, b, φ, ι, S, c, τ, hKA, hv, hτ, hN⟩ := exists_isThreadedKnot hot hL
    (A := insert w (⋃ i, arc (F i))) ((isCompact_iUnion hF).insert w).isClosed (by
      refine insert_subset (Or.inl hw.1) (iUnion_subset fun i => ?_)
      rintro _ ⟨t, ht, rfl⟩
      by_cases hq : F i (t, 0) ∈ L.carrier
      · exact Or.inr hq
      · exact Or.inl ⟨(strip_mem h.isArcBasis i (w := ⟨t, 0⟩) ⟨ht, by norm_num⟩).resolve_right hq,
          hq⟩) (by
      rw [insert_inter_of_notMem (show w ∉ L.carrier from hw.1.2)]
      refine ((finite_range fun i => F i (0, 0)).union (finite_range fun i => F i (1, 0))).subset ?_
      rintro _ ⟨hq, hqL⟩
      obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hq
      rcases hFL i t ht hqL with rfl | rfl
      exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨i, rfl⟩])
  have hwK : w ∉ range (K 0) := fun hwK => disjoint_left.1 hKA hwK (mem_insert w _)
  have hK : IsCompact (range (K 0)) := hv.choose_spec.2.isThreaded.isCompact
  -- strips off the knot, and half twists to a book with a null knot in its page
  obtain ⟨δ, E, hB, hEU, η, hη, h0⟩ := h.exists_isNullGenerator hx hT hπT hxF
    (U := (range (K 0))ᶜ ∩ {w}ᶜ) (hK.isClosed.isOpen_compl.inter isOpen_compl_singleton)
    fun i q hq => ⟨fun hqK => disjoint_left.1 hKA hqK
      (mem_insert_of_mem w (mem_iUnion.2 ⟨i, hq⟩)), by
      obtain ⟨t, ht, rfl⟩ := hq
      exact fun he => hw.2 (mem_iUnion.2 ⟨i, (t, 0), ⟨ht, by norm_num⟩, he⟩)⟩
  have hwE : ∀ i, w ∉ E i '' (Icc 0 1 ×ˢ Icc (-1) 1) := fun i hi => (hEU i hi).2 rfl
  obtain ⟨n', d', L', T', π', δ', E', htwists, hnull⟩ :=
    IsKnotBook.exists_halfTwists (K := K) (a := a) (b := b) (φ := φ) (S := S) (c := c) (τ := τ)
      ⟨hB, hπ, hw.1, hwE, hwK, fun i => disjoint_right.2 fun _ hq => (hEU i hq).1, hv, hτ, hN⟩
  have hjoin := HalfTwists.joinsWindows (o := o) (w := w)
    (fun Q G => followsPage_joinsWindows (X := reversedBased o w) (Q := Q) (G := G))
    (fun v v' W W' => joinsWindows_of_isEmpty (X := reversedBased o w) W W' v v') htwists hB hw.1
  obtain ⟨c, hc, ⟨⟨h1, h2⟩, h3⟩, h4⟩ := exists_abs_lt_of_ae
    (((hjoin.and (hB.ae_exists_turn_vertex hw.1 hwE)).and
      (hnull.isStripBook.ae_exists_turn_vertex hnull.mem_openPage hnull.notMem_strip)).and
      hnull.ae_isNullGenerator) (lt_min hη (show (0 : ℝ) < 1 / 4 by norm_num))
  obtain ⟨hcη, hc4⟩ := lt_min_iff.1 hc
  obtain ⟨v₁, H₁, x₁, hH₁, hx₁⟩ := h2 hc4 s
  obtain ⟨v₂, H₂, x₂, hH₂, hx₂⟩ := h3 hc4 s
  obtain ⟨h5, h6⟩ := h1 hc4 hH₁ hH₂ hx₁ hx₂
  refine h0 c hcη v₁ H₁ x₁ hH₁ hx₁ fun hs => ?_
  have h7 := spansWindows_of_isContactDiagram (hx₁.isContactDiagram hL hH₁) hs
    (hx₁.meeting_eq hH₁ hc4 (j := id) (by simp) (fun i hi => absurd ⟨i, rfl⟩ hi)
      fun i hi => absurd ⟨i, rfl⟩ hi)
  exact h5.isNullGenerator h7 (h6 id h7) (h4 hc4 s v₂ H₂ x₂ hH₂ hx₂) hs

end FurtherProofs.ContactClass

end
