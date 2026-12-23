/-
Lemmas only: sampled chains as finite sets of squares.
-/
import Canon.Lemmas.FloerLinks.Detection.Balance.Pieces
import Canon.Lemmas.FloerLinks.Detection.Tongue.Push

/-!
# Sampled chains as finite sets of squares

The squares of a sampled chain are different, so the chain can be seen on the finite set of its
squares, with the signs and the levels as functions of the square.  Sole free squares and pieces
are the same there.

## Main definitions

* `FloerLinks.Detection.squareState`: signs and levels as functions of the square.

## Main results

* `FloerLinks.Detection.IsSampledChain.comp_equiv`
* `FloerLinks.Detection.IsSampledChain.onImage`
-/

open Grid.Cubical Relation Finset

namespace FloerLinks.Detection

variable {ι ι' : Type*} {lo hi : Vertex} {S : Finset Vertex} {next : Equiv.Perm Vertex}
  {sq : ι → Square} {τ : ι → ℤˣ} {lev : ι → ℕ}

/-- Sectors see one sign also for a renamed family. -/
theorem seesOneSign_comp_equiv (e : ι' ≃ ι) {v : Vertex} {o : Lattice.Octant} :
    SeesOneSign (sq ∘ e) (τ ∘ e) v o ↔ SeesOneSign sq τ v o := by
  unfold SeesOneSign
  rw [e.surjective.range_comp]
  exact exists_congr fun b => forall_congr' fun o' => forall_congr' fun p =>
    ⟨fun h t => e.apply_symm_apply t ▸ h (e.symm t), fun h t => h (e t)⟩

/-- Sole free squares keep being so when the family is renamed. -/
theorem isSoleFreeAt_comp_equiv (e : ι' ≃ ι) {t : ι'} {v : Vertex} :
    IsSoleFreeAt (sq ∘ e) (τ ∘ e) t v ↔ IsSoleFreeAt sq τ (e t) v := by
  simp only [IsSoleFreeAt, seesOneSign_comp_equiv, e.surjective.range_comp, Function.comp_apply]

/-- Piece steps keep being so when the family is renamed. -/
theorem isPieceStep_comp_equiv (e : ι' ≃ ι) {t t' : ι'} :
    IsPieceStep S next (sq ∘ e) (τ ∘ e) t t' ↔ IsPieceStep S next sq τ (e t) (e t') := by
  refine exists_congr fun u => exists_congr fun v => and_congr_right fun _ => and_congr .rfl
    (and_congr .rfl ⟨fun h r hr => ?_, fun h r hr => (h (e r) hr).imp (e.injective ·)
      (e.injective ·)⟩)
  have hr' : edgeSign (sq ∘ e) (τ ∘ e) (e.symm r) u v ≠ 0 := by
    simpa [edgeSign] using hr
  simpa [Equiv.symm_apply_eq] using h (e.symm r) hr'

/-- Pieces keep being so when the family is renamed. -/
theorem reflTransGen_isPieceStep_comp_equiv (e : ι' ≃ ι) {t t' : ι'} :
    ReflTransGen (IsPieceStep S next (sq ∘ e) (τ ∘ e)) t t' ↔
      ReflTransGen (IsPieceStep S next sq τ) (e t) (e t') := by
  refine ⟨fun h => h.lift e fun _ _ => (isPieceStep_comp_equiv e).1, fun h => ?_⟩
  have := h.lift (p := IsPieceStep S next (sq ∘ e) (τ ∘ e)) e.symm fun a b hab =>
    (isPieceStep_comp_equiv e).2 (by simpa using hab)
  simpa [Function.onFun] using this

variable [Fintype ι] [Fintype ι']

/-- **A renamed sampled chain is a sampled chain.** -/
theorem IsSampledChain.comp_equiv (h : IsSampledChain lo hi S next sq τ lev) (e : ι' ≃ ι) :
    IsSampledChain lo hi S next (sq ∘ e) (τ ∘ e) (lev ∘ e) := by
  have hedge : ∀ t u v, edgeSign (sq ∘ e) (τ ∘ e) t u v = edgeSign sq τ (e t) u v :=
    fun _ _ _ => rfl
  have hrange : Set.range (sq ∘ e) = Set.range sq := e.surjective.range_comp sq
  refine ⟨h.injective.comp e.injective, fun t => h.inner _, fun t => h.margin _, h.curve,
    fun u v => ?_, hrange.symm ▸ h.acute, fun u v huv => ?_, fun u v t hc ht => ?_,
    fun t v hv hS => ?_, fun v hv o p hx hone => ?_, fun t => ?_,
    fun ε neg hneg A hA => ?_⟩
  · rw [← h.boundary u v]
    refine sum_equiv e (fun t => by simp) fun t _ => rfl
  · obtain ⟨t₀, t₁, h₀, h₁, hs₀, hs₁, hall⟩ := h.knot u v huv
    refine ⟨e.symm t₀, e.symm t₁, by simpa using h₀, by simpa using h₁,
      by simpa [hedge] using hs₀, by simpa [hedge] using hs₁, fun t ht => ?_⟩
    simpa [Equiv.eq_symm_apply] using hall (e t) ht
  · obtain ⟨r, r', hlev, hr, hr', hall⟩ := h.edges u v (e t) hc ht
    refine ⟨e.symm r, e.symm r', by simpa using hlev, by simpa [hedge] using hr,
      by simpa [hedge] using hr', fun x hx hxr hxr' => ?_⟩
    have := hall (e x) hx (fun he => hxr (e.injective (by simpa using he)))
      (fun he => hxr' (e.injective (by simpa using he)))
    refine ⟨by simpa using this.1, fun x' hx' => ?_⟩
    simpa [Equiv.eq_symm_apply] using this.2 (e x') hx'
  · obtain ⟨r, hr⟩ := h.free (e t) v hv hS
    exact ⟨e.symm r, (isSoleFreeAt_comp_equiv e).2 (by simpa using hr)⟩
  · exact h.onCurve v hv o p (hrange ▸ hx) ((seesOneSign_comp_equiv e).1 hone)
  · obtain ⟨r, u, v, huv, hr, hpass⟩ := h.reach (e t)
    refine ⟨e.symm r, u, v, huv, by simpa [hedge] using hr, ?_⟩
    have := hpass.lift (p := TonguePasses S next (sq ∘ e) (τ ∘ e)) e.symm
      fun a b ⟨x, y, hxy, hy, hy', hall⟩ => ⟨x, y, hxy, by simpa [hedge] using hy,
        by simpa [hedge] using hy', fun r hr => by
          simpa [Equiv.eq_symm_apply] using hall (e r) (by simpa [hedge] using hr)⟩
    simpa [Function.onFun] using this
  · rw [hrange] at hA ⊢
    exact h.exact ε neg (fun t => by simpa using hneg (e.symm t)) A hA

/-- The signs and levels of a family of different squares as functions of the square. -/
noncomputable def squareState (sq : ι → Square) (a : TongueState ι) : TongueState Square :=
  ⟨a.S, a.next, Function.extend sq a.τ fun _ => 1, Function.extend sq a.lev fun _ => 0⟩

/-- The family as the finite set of its squares. -/
noncomputable def imageEquiv (hsq : Function.Injective sq) :
    ↥(univ.image sq) ≃ ι :=
  ((Equiv.ofInjective sq hsq).trans (Equiv.subtypeEquivRight fun x => by simp)).symm

/-- The square of an index of the finite set. -/
theorem imageEquiv_spec (hsq : Function.Injective sq)
    (x : ↥(univ.image sq)) : sq (imageEquiv hsq x) = x.1 := by
  obtain ⟨t, rfl⟩ : ∃ t, (imageEquiv hsq).symm t = x := ⟨_, Equiv.symm_apply_apply _ _⟩
  rw [Equiv.apply_symm_apply]
  rfl

/-- The state on the finite set is the renamed one. -/
theorem squareState_comp (hsq : Function.Injective sq) (a : TongueState ι) :
    (Subtype.val : ↥(univ.image sq) → Square) = sq ∘ imageEquiv hsq ∧
      (fun x : ↥(univ.image sq) => (squareState sq a).τ x.1) =
        a.τ ∘ imageEquiv hsq ∧
      (fun x : ↥(univ.image sq) => (squareState sq a).lev x.1) =
        a.lev ∘ imageEquiv hsq := by
  refine ⟨funext fun x => (imageEquiv_spec hsq x).symm, funext fun x => ?_, funext fun x => ?_⟩
  · simp only [squareState, ← imageEquiv_spec hsq x, hsq.extend_apply, Function.comp_apply]
  · simp only [squareState, ← imageEquiv_spec hsq x, hsq.extend_apply, Function.comp_apply]

/-- **A sampled chain on the finite set of its squares.** -/
theorem IsSampledChain.onImage {a : TongueState ι}
    (h : IsSampledChain lo hi a.S a.next sq a.τ a.lev) :
    IsSampledChain lo hi (squareState sq a).S (squareState sq a).next
      (Subtype.val : ↥(univ.image sq) → Square)
      (fun x => (squareState sq a).τ x.1) fun x => (squareState sq a).lev x.1 := by
  obtain ⟨e₁, e₂, e₃⟩ := squareState_comp h.injective a
  rw [e₂, e₃, e₁]
  exact h.comp_equiv _

/-- Sole free squares on the finite set of squares. -/
theorem isSoleFreeAt_squareState (hsq : Function.Injective sq) (a : TongueState ι) {t : ι}
    {v : Vertex} (ht : sq t ∈ univ.image sq) :
    IsSoleFreeAt (Subtype.val : ↥(univ.image sq) → Square)
        (fun x => (squareState sq a).τ x.1) ⟨sq t, ht⟩ v ↔
      IsSoleFreeAt sq a.τ t v := by
  obtain ⟨e₁, e₂, -⟩ := squareState_comp hsq a
  rw [e₂, e₁, isSoleFreeAt_comp_equiv, show imageEquiv hsq ⟨sq t, ht⟩ = t from
    hsq (imageEquiv_spec hsq _)]

/-- Pieces on the finite set of squares. -/
theorem reflTransGen_isPieceStep_squareState (hsq : Function.Injective sq) (a : TongueState ι)
    {t t' : ι} (ht : sq t ∈ univ.image sq) (ht' : sq t' ∈ univ.image sq) :
    ReflTransGen (IsPieceStep a.S a.next (Subtype.val : ↥(univ.image sq) → Square)
        fun x => (squareState sq a).τ x.1) ⟨sq t, ht⟩ ⟨sq t', ht'⟩ ↔
      ReflTransGen (IsPieceStep a.S a.next sq a.τ) t t' := by
  obtain ⟨e₁, e₂, -⟩ := squareState_comp hsq a
  rw [e₂, e₁, reflTransGen_isPieceStep_comp_equiv,
    show imageEquiv hsq ⟨sq t, ht⟩ = t from hsq (imageEquiv_spec hsq _),
    show imageEquiv hsq ⟨sq t', ht'⟩ = t' from hsq (imageEquiv_spec hsq _)]

/-- The count of the first level on the finite set of squares. -/
theorem firstLevelCount_squareState (hsq : Function.Injective sq) (a : TongueState ι) :
    firstLevelCount a.S (Subtype.val : ↥(univ.image sq) → Square)
        (fun x => (squareState sq a).lev x.1) = firstLevelCount a.S sq a.lev := by
  classical
  obtain ⟨e₁, -, e₃⟩ := squareState_comp hsq a
  rw [e₃, e₁]
  set e := imageEquiv hsq
  have hfilter : (univ.filter fun x => (a.lev ∘ e) x = 0).image e =
      univ.filter fun t => a.lev t = 0 := by
    ext t
    simp only [mem_image, mem_filter, mem_univ, true_and, Function.comp_apply]
    exact ⟨fun ⟨x, hx, hxt⟩ => hxt ▸ hx, fun ht => ⟨e.symm t, by simpa using ht, by simp⟩⟩
  unfold firstLevelCount
  rw [← hfilter, image_biUnion, card_image_of_injective _ e.injective]
  rfl

end FloerLinks.Detection
