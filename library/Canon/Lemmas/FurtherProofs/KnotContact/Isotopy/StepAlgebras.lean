/-
Small steps between two knots give isomorphic Legendrian algebras.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismCount
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.CobordismRelations
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalDifferential
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.MatchedAlgebras
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.StepDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Weights.PullBack

/-!
# Small steps and the algebra of a conormal torus

A small step is a generic cobordism with one strip at each chord that has a name on both sides, and
with letters of smaller rank otherwise.  So it matches the generators of the Legendrian algebras of
the two knots, up to pairs of generators that cancel.

## Main results

* `KnotContact.HasShortLetters.lt_or_isStrip`: the letters of the rigid discs of one link.
* `KnotContact.Cobordism.IsSmallStep.isGeneric`: small steps are generic cobordisms.
* `KnotContact.Cobordism.IsSmallStep.isStableTameIsomorphic`: the algebras are isomorphic.
-/

open Set NgDGA

noncomputable section

namespace KnotContact

/-- Names of the elements with a property that pairs have together. -/
theorem exists_equiv_subtype {X R I Q : Type*} (e : I ⊕ (Q ⊕ Q) ≃ X) {P : X → Prop} {P' : I → Prop}
    (hI : ∀ i, P (e (.inl i)) ↔ P' i) (hQ : ∀ q, P (e (.inr (.inl q))) ↔ P (e (.inr (.inr q))))
    {f : R → X} (hf : f.Injective) (hr : range f = {x | P x}) :
    ∃ e' : {i // P' i} ⊕ ({q // P (e (.inr (.inl q)))} ⊕ {q // P (e (.inr (.inl q)))}) ≃ R,
      ∀ x, f (e' x) = e (x.map Subtype.val (Sum.map Subtype.val Subtype.val)) := by
  choose g hg using fun x : {i // P' i} ⊕
      ({q // P (e (.inr (.inl q)))} ⊕ {q // P (e (.inr (.inl q)))}) =>
    hr.superset (show P (e (x.map Subtype.val (Sum.map Subtype.val Subtype.val))) by
      obtain i | q | q := x
      exacts [(hI _).2 i.2, q.2, (hQ _).1 q.2])
  refine ⟨.ofBijective g ⟨fun x y hxy => ?_, fun r => ?_⟩, hg⟩
  · have h1 := e.injective ((hg x).symm.trans ((congrArg f hxy).trans (hg y)))
    exact Sum.map_injective.2 ⟨Subtype.val_injective,
      Sum.map_injective.2 ⟨Subtype.val_injective, Subtype.val_injective⟩⟩ h1
  · have h1 : P (f r) := hr.subset (mem_range_self r)
    obtain ⟨i | q | q, hx⟩ := e.surjective (f r) <;> rw [← hx] at h1
    · exact ⟨.inl ⟨i, (hI i).1 h1⟩, hf ((hg _).trans hx)⟩
    · exact ⟨.inr (.inl ⟨q, h1⟩), hf ((hg _).trans hx)⟩
    · exact ⟨.inr (.inr ⟨q, (hQ q).2 h1⟩), hf ((hg _).trans hx)⟩

section Link

variable {K : SpaceKnot} {p : Space} {J : Phase → Phase →L[ℝ] Phase} {I Q : Type*}
  {e : I ⊕ (Q ⊕ Q) ≃ LinkChord K p} {w : I ⊕ Q → ℕ}

/-- The letters of a rigid disc have smaller ranks than the chord at infinity, or it is the strip
of a pair. -/
theorem HasShortLetters.lt_or_isStrip (hs : HasShortLetters J e w) (h : HasPairs J e)
    {D : LinkDisc K p J} (hD : D.IsDifferentialShape)
    (hr : D.top.degree = ∑ i, (D.chord i).degree + 1) :
    (∀ i, w (pairName e (D.chord i)) < w (pairName e D.top)) ∨
      ∃ q, D.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) := by
  refine (hs D hD).imp_right fun ⟨h1, h2⟩ => ?_
  have : Subsingleton (Fin D.arity) := Fin.subsingleton_iff_le_one.2 h1.le
  let i : Fin D.arity := ⟨0, by omega⟩
  replace h2 := h2 i
  rw [Fintype.sum_subsingleton _ i] at hr
  obtain ⟨x, hx⟩ := e.surjective D.top
  obtain ⟨y, hy⟩ := e.surjective (D.chord i)
  have key (q) (hx' : x = .inr (.inl q)) (hy' : y = .inr (.inr q)) :
      ∃ q, D.IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) :=
    ⟨q, by rw [← hx, hx'], h1, fun j => ⟨by rw [Subsingleton.elim j i, ← hy, hy'], hD j⟩⟩
  rw [← hx, ← hy] at h2 hr
  obtain a | q | q := x <;> obtain b | q' | q' := y <;>
    simp only [pairName, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr, Sum.elim_inl,
      Sum.elim_inr, id, reduceCtorEq, Sum.inl.injEq, Sum.inr.injEq] at h2 <;> subst h2
  · omega
  · omega
  · exact key _ rfl rfl
  · have := h.degree_eq q'
    omega
  · omega

variable {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)}

/-- The letters of the differential of a rigid disc on the torus. -/
private theorem lt_or_isStrip_toLinkDisc (hs : HasShortLetters J e w) (h : HasPairs J e)
    {D : ConeDisc K J} (hD : D.IsRigid) :
    (∀ i, w (pairName e ((D.negative i).toLinkChord p)) <
      w (pairName e (D.positive.toLinkChord p))) ∨
      ∃ q, (D.toLinkDisc p).IsStrip (e (.inr (.inl q))) (e (.inr (.inr q))) :=
  hs.lt_or_isStrip h (D := D.toLinkDisc p) (fun _ => rfl) (by
    change (D.positive.toLinkChord p).degree = ∑ i, ((D.negative i).toLinkChord p).degree + 1
    simp only [ReebChord.degree_toLinkChord]
    exact hD)

/-- The differential of a chord that is not the first one of a pair has letters of smaller rank. -/
theorem IsFramedDifferential.mem_below_of_ne (hd : IsFramedDifferential K J d)
    (h : HasPairs J e) (hs : HasShortLetters J e w) {c : ReebChord K}
    (hc : ∀ q, c.toLinkChord p ≠ e (.inr (.inl q))) :
    d c ∈ below Coefficient (fun c => w (pairName e (c.toLinkChord p)))
      (w (pairName e (c.toLinkChord p))) :=
  hd.mem_below fun D hD hr i => by
    subst hD
    exact (lt_or_isStrip_toLinkDisc hs h hr).resolve_right (fun ⟨q, hq⟩ => hc q hq.1) i

/-- The differential of the first chord of a pair is a unit times the second one, up to letters of
smaller rank. -/
theorem IsFramedDifferential.exists_unit_of_pair (hd : IsFramedDifferential K J d)
    (h : HasPairs J e) (hs : HasShortLetters J e w) (hp : ∀ s, K 0 s ≠ p) {x y : ReebChord K}
    {q : Q} (hx : x.toLinkChord p = e (.inr (.inl q)))
    (hy : y.toLinkChord p = e (.inr (.inr q))) :
    ∃ u : Coefficientˣ, d x - (u : Coefficient) • FreeAlgebra.ι Coefficient y ∈
      below Coefficient (fun c => w (pairName e (c.toLinkChord p)))
        (w (pairName e (y.toLinkChord p))) := by
  obtain ⟨D, hD⟩ := h.exists_isStrip q
  obtain ⟨_, _, cap, _⟩ := hd.exists_count
  let t : (linkKind (fun _ _ _ => True) (ReebChord.toLinkChord p) fun c =>
      (cap c).toEndOperator).Disc :=
    ⟨D, (x, fun _ => y), hD.1.trans hx.symm, fun i => ⟨(hD.2.2 i).2, (hD.2.2 i).1.trans hy.symm⟩⟩
  have hxy : x.degree = y.degree + 1 := by
    rw [← x.degree_toLinkChord (p := p), ← y.degree_toLinkChord (p := p), hx, hy, h.degree_eq]
  have hr : (torusDisc hp t).IsRigid := by
    change x.degree = ∑ _ : Fin D.arity, y.degree + 1
    simp [hD.2.1, hxy]
  refine hd.exists_unit hr hD.2.1 (y := y) (fun _ => rfl) fun E hE hE' => ?_
  replace hE : E.positive = x := hE
  have hw : w (pairName e (x.toLinkChord p)) = w (pairName e (y.toLinkChord p)) := by
    simp [pairName, hx, hy]
  obtain h1 | ⟨q', h1⟩ := lt_or_isStrip_toLinkDisc (p := p) hs h hE'
  · exact .inr fun i => (h1 i).trans_eq (by rw [hE, hw])
  · obtain rfl : q' = q := by
      have h2 : E.positive.toLinkChord p = _ := h1.1
      rw [hE, hx] at h2
      simpa using h2.symm
    exact .inl ((ConeDisc.isSame_iff _ _).2 (h.isMoved q' D _ hD h1))

end Link

section Step

variable {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space} {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
  {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {I Q₀ Q₁ : Type*} {e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ LinkChord K₀ p₀}
  {e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ LinkChord K₁ p₁} {w₀ : I ⊕ Q₀ → ℕ} {w₁ : I ⊕ Q₁ → ℕ}

/-- **Small steps are generic cobordisms** for generic data at their ends. -/
theorem Cobordism.IsSmallStep.isGeneric {X Y : Type} {M₁ : CountData K₁ p₁ X}
    {M₀ : CountData K₀ p₀ Y} {τ : M₁.coordinates.FramedChord → M₀.coordinates.FramedChord}
    (h : C.IsSmallStep e₀ e₁ w₀ w₁) (h₁ : M₁.IsGeneric J₁) (h₀ : M₀.IsGeneric J₀)
    (hexp : M₁.exponent = M₀.exponent) (hiff : range M₁.chord = univ ↔ range M₀.chord = univ)
    (hτ : LinkCoordinates.IsPullBack C.map τ)
    (hprod : ∀ E : LinkDisc K₁ p₁ J₁, E.top ∈ range M₁.chord → E.IsProductShape → E.IsRegular) :
    C.IsGeneric M₁ M₀ τ where
  upper := h₁
  lower := h₀
  exponent_eq := hexp
  range_eq_univ_iff := hiff
  isShort := h.isShort
  isPullBack := hτ
  isRegular D := by
    refine h.isRegular D.1 (.inl fun i => by rw [D.2.2.2 i]; rfl) fun E hE hE' => ?_
    replace hE : E.top = M₁.chord D.2.1.1 := hE.trans D.2.2.1
    obtain h2 | h2 := hE'
    · exact h₁.isRegular ⟨E, (D.2.1.1, fun i => (i.cast h2).elim0), hE,
        fun i => (i.cast h2).elim0⟩
    · exact hprod E ⟨_, hE.symm⟩ h2.2

/-- **Small steps give stable tame isomorphisms** of the Legendrian algebras. -/
theorem Cobordism.IsSmallStep.isStableTameIsomorphic [Finite I] [Finite Q₀] [Finite Q₁]
    (h : C.IsSmallStep e₀ e₁ w₀ w₁) (hn₀ : HasMorseLinkChords K₀ p₀)
    (hn₁ : HasMorseLinkChords K₁ p₁)
    {d₀ : ReebChord K₀ → FreeAlgebra Coefficient (ReebChord K₀)}
    {d₁ : ReebChord K₁ → FreeAlgebra Coefficient (ReebChord K₁)}
    (hd₀ : IsFramedDifferential K₀ J₀ d₀) (hd₁ : IsFramedDifferential K₁ J₁ d₁) :
    IsStableTameIsomorphic ReebChord.degree d₁ ReebChord.degree d₀ := by
  obtain ⟨N₁, hN₁, cap₁, path₁, C₁, h₁⟩ := hd₁.exists_count
  obtain ⟨N₀, hN₀, cap₀, path₀, C₀, h₀⟩ := hd₀.exists_count
  obtain ⟨⟨S₁, f₁, κ₁, ch₁, cp₁⟩, C₁', hM₁, rfl, rfl, rfl, hv₁⟩ :=
    exists_isGeneric_count hd₁.1 hn₁ C₁
  obtain ⟨⟨S₀, f₀, κ₀, ch₀, cp₀⟩, C₀', hM₀, rfl, rfl, rfl, hv₀⟩ :=
    exists_isGeneric_count hd₀.1 hn₀ C₀
  obtain ⟨τ, hτ₁, hτ₂, hτ₃⟩ :=
    LinkCoordinates.exists_pullBack S₀ S₁ C.map_knot C.map_point h.norm_fderiv_sub_le
  have hne {K : SpaceKnot} {p : Space} (hp : ∀ s, K 0 s ≠ p) :
      range (ReebChord.toLinkChord (K := K) p) ≠ univ := fun h => by
    obtain ⟨c, hc⟩ := LinkChord.exists_not_isPure hp
    exact hc (ReebChord.range_toLinkChord.subset (h ▸ mem_univ c))
  have hgen := h.isGeneric (τ := τ) hM₁ hM₀ rfl
    (iff_of_false (hne hn₁.notMem) (hne hn₀.notMem)) ⟨hτ₁, hτ₂, hτ₃⟩ fun E ⟨c, hc⟩ hE => by
      obtain ⟨s, hs, -⟩ := c.start_mem
      exact absurd (hs.trans ((congrArg (fun c => c.start.1) hc).trans hE.1.1.1)) (hn₁.notMem s)
  obtain ⟨F⟩ := hgen.nonempty_count
  -- the relations between the counts
  have hdeg {K : SpaceKnot} (p : Space) :
      (fun c : ReebChord K => (c.toLinkChord p).degree) = ReebChord.degree :=
    funext fun c => c.degree_toLinkChord
  have hsq₁ := isSemifree_conormalValue C₁ fun c => by
    rw [← hv₁, ← hdeg p₁]
    exact hM₁.wordDer_value_eq_zero (C := C₁') c
  have hsq₀ := isSemifree_conormalValue C₀ fun c => by
    rw [← hv₀, ← hdeg p₀]
    exact hM₀.wordDer_value_eq_zero (C := C₀') c
  have hF (c) := hgen.wordHom_value_eq (C₁ := C₁') (F := F) (C₀ := C₀') c
  rw [hv₁, hv₀, show CountData.degree _ = ReebChord.degree from hdeg p₀] at hF
  replace hF (c) := Cobordism.chainMap_conormalValue (cap₁ := cap₁) (cap₀ := cap₀) F C₁ C₀ c (hF c)
  rw [← h₁] at hsq₁ hF
  rw [← h₀] at hsq₀ hF
  -- the names of the pure chords
  obtain ⟨e₁', he₁⟩ := exists_equiv_subtype e₁ (P' := fun i => (e₁ (.inl i)).IsPure)
    (fun _ => .rfl) h.upper.isPure_iff ReebChord.toLinkChord_injective ReebChord.range_toLinkChord
  obtain ⟨e₀', he₀⟩ := exists_equiv_subtype e₀ (P' := fun i => (e₁ (.inl i)).IsPure)
    h.isPure_iff h.lower.isPure_iff ReebChord.toLinkChord_injective ReebChord.range_toLinkChord
  refine isStableTameIsomorphic_of_hasLeadingDisc hsq₀ hsq₁ hF e₁' e₀'
    (w₁ := fun c => w₁ (pairName e₁ (c.toLinkChord p₁)))
    (w₀ := fun c => w₀ (pairName e₀ (c.toLinkChord p₀))) (fun i => ?_) (fun q => ?_) (fun q => ?_)
    (fun i => h.hasLeadingDisc ReebChord.toLinkChord_injective F (he₁ _) (he₀ _))
    (fun q => h.rank_lt F (he₁ (.inr q)))
    (fun i => hd₁.mem_below_of_ne h.upper h.upper_short fun q => ?_)
    (fun i => hd₀.mem_below_of_ne h.lower h.lower_short fun q => ?_)
    (fun q => hd₁.exists_unit_of_pair h.upper h.upper_short hn₁.notMem (he₁ _) (he₁ _))
    (fun q => hd₀.exists_unit_of_pair h.lower h.lower_short hn₀.notMem (he₀ _) (he₀ _))
    (fun q => hd₁.mem_below_of_ne h.upper h.upper_short fun q => ?_)
    fun q => hd₀.mem_below_of_ne h.lower h.lower_short fun q => ?_
  all_goals simp [he₀, he₁, pairName, h.rank_eq]

end Step

end KnotContact

end
