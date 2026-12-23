/-
Loops of steps off a set are trivial when composites of bends do not depend on the bends.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.SideTower
import Canon.Lemmas.FurtherProofs.FloerNaturality.Bumps.Proofs.Squares

/-!
# Loops of steps and bends

Every composite of steps off a set, followed by bends, is a composite of bends followed by a
diffeomorphism at rest near the set. So the loops at a side are trivial as soon as two composites of
bends from this side agree whenever a diffeomorphism at rest near the set carries the end of the one
to that of the other.

## Main results

* `FurtherProofs.FloerNaturality.isSimpleOff_of_isBendComposite`
-/

noncomputable section

open CategoryTheory Set Filter FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

universe u v

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {C : Type u} [Category.{v} C] {S : SideFunctor X C}
  {K : Set X.carrier} {U V W V' W' : BasedSide X}

theorem IsBendComposite.tail {φ : S.obj U ≅ S.obj V} {β : S.obj V ≅ S.obj W}
    (h : IsBendComposite S K U φ) (hw : X.basepoint ∈ K) (hβ : IsBendIso K β) :
    IsBendComposite S K U (φ ≪≫ β) :=
  let ⟨_, hψ, hψK, hβ⟩ := hβ
  h.bend hψ (disjoint_right.1 hψK hw) hψK hβ

theorem IsBendComposite.trans {φ : S.obj U ≅ S.obj V} {φ' : S.obj V ≅ S.obj W}
    (h : IsBendComposite S K U φ) (h' : IsBendComposite S K V φ') :
    IsBendComposite S K U (φ ≪≫ φ') := by
  induction h' with
  | refl => rwa [Iso.trans_refl]
  | bend _ hψ hw hψK hβ ih =>
    rw [← Iso.trans_assoc]
    exact ih.bend hψ hw hψK hβ

/-! ### The boundary near the set -/

/-- Sides that agree near `K` have the same boundary points in `K`. -/
theorem frontier_inter_eq {A B : Set X.carrier} (h : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, (y ∈ A ↔ y ∈ B)) :
    frontier A ∩ K = frontier B ∩ K :=
  Set.ext fun x => and_congr_left fun hx => mem_frontier_iff_of_eventually (h x hx)

theorem IsBendIso.frontier_inter_eq {β : S.obj V ≅ S.obj W} (h : IsBendIso K β) :
    frontier W.carrier ∩ K = frontier V.carrier ∩ K :=
  let ⟨_, hψ, hK, _⟩ := h
  FloerNaturality.frontier_inter_eq fun _ hx =>
    eventually_mem_iff_of_isBendIn hψ (disjoint_right.1 hK hx)

theorem IsBendComposite.frontier_inter_eq {φ : S.obj V ≅ S.obj W} (h : IsBendComposite S K V φ) :
    frontier W.carrier ∩ K = frontier V.carrier ∩ K := by
  induction h with
  | refl => rfl
  | bend _ hψ _ hψK hβ ih => rw [IsBendIso.frontier_inter_eq ⟨_, hψ, hψK, hβ⟩, ih]

/-! ### Bends after diffeomorphisms and after other bends -/

/-- Bends are carried along. -/
theorem AgreeOff.exists_bend {φ : S.obj U ≅ S.obj V} {φ' : S.obj U ≅ S.obj V'}
    {β : S.obj V ≅ S.obj W} (h : AgreeOff K φ φ') (hn : S.IsNatural) (hw : X.basepoint ∈ K)
    (hβ : IsBendIso K β) : ∃ (W' : BasedSide X) (β' : S.obj V' ≅ S.obj W'),
      IsBendIso K β' ∧ AgreeOff K (φ ≪≫ β) (φ' ≪≫ β') := by
  obtain ⟨d, hd, hV, hdK, rfl⟩ := h
  obtain ⟨ψ, hψ, hψK, hβ⟩ := hβ
  have hW : d.toDiffeomorph '' W.carrier = (W.image d).carrier := rfl
  obtain ⟨β', hβ', hβ'', e⟩ :=
    exists_isBend_movedChart hn hψ (disjoint_right.1 hψK hw) hβ hd hV hW
  exact ⟨W.image d, β', ⟨_, hβ', disjoint_movedChart hdK hψK, hβ''⟩, d, hd, hW, hdK, by
    rw [Iso.trans_assoc, e, Iso.trans_assoc]⟩

/-- Composites of bends are carried along. -/
theorem AgreeOff.exists_isBendComposite {φ : S.obj U ≅ S.obj V} {φ' : S.obj U ≅ S.obj V'}
    {s : S.obj V ≅ S.obj W} (h : AgreeOff K φ φ') (hn : S.IsNatural) (hw : X.basepoint ∈ K)
    (hs : IsBendComposite S K V s) : ∃ (W' : BasedSide X) (s' : S.obj V' ≅ S.obj W'),
      IsBendComposite S K V' s' ∧ AgreeOff K (φ ≪≫ s) (φ' ≪≫ s') := by
  induction hs with
  | refl => exact ⟨V', Iso.refl _, .refl, by rwa [Iso.trans_refl, Iso.trans_refl]⟩
  | bend _ hψ _ hψK hβ ih =>
    obtain ⟨W', s', hs', h'⟩ := ih
    obtain ⟨Q, β', hβ', h''⟩ := h'.exists_bend hn hw ⟨_, hψ, hψK, hβ⟩
    exact ⟨Q, s' ≪≫ β', hs'.tail hw hβ', by rwa [← Iso.trans_assoc, ← Iso.trans_assoc]⟩

/-- A bend and a composite of bends of one side are completed to a square. -/
theorem exists_square_of_isBendComposite (hn : S.IsNatural) (hc : BendsCommute S)
    (hK : IsClosed K) (hw : X.basepoint ∈ K) (hV : frontier V.carrier ∩ K ⊆ {X.basepoint})
    {β : S.obj V ≅ S.obj W} {s : S.obj V ≅ S.obj W'} (hβ : IsBendIso K β)
    (hs : IsBendComposite S K V s) :
    ∃ (Q Q' : BasedSide X) (s' : S.obj W ≅ S.obj Q) (β' : S.obj W' ≅ S.obj Q'),
      IsBendComposite S K W s' ∧ IsBendIso K β' ∧ AgreeOff K (β ≪≫ s') (s ≪≫ β') := by
  induction hs with
  | refl =>
    exact ⟨W, W, Iso.refl _, β, .refl, hβ, by
      rw [Iso.trans_refl, Iso.refl_trans]; exact .refl hn β⟩
  | @bend Q R s γ ψ hs hψ _ hψK hγ ih =>
    obtain ⟨P, P', s', β', hs', hβ', h⟩ := ih
    obtain ⟨R₁, R₂, γ', β'', hγ', hβ'', h'⟩ := exists_square hn hc hK hw
      (hs.frontier_inter_eq.trans_subset hV) hβ' ⟨ψ, hψ, hψK, hγ⟩
    obtain ⟨R₃, γ'', hγ'', h''⟩ := (h.symm hn).exists_bend hn hw hγ'
    refine ⟨R₃, R₂, s' ≪≫ γ'', β'', hs'.tail hw hγ'', hβ'', ?_⟩
    have h1 := h'.trans_left s
    rw [← Iso.trans_assoc, ← Iso.trans_assoc] at h1
    rw [← Iso.trans_assoc]
    exact (h''.symm hn).trans h1

/-! ### Composites of steps -/

/-- The isomorphism, followed by bends, is a composite of bends followed by a diffeomorphism at rest
near `K`. -/
def IsFraction (K : Set X.carrier) (φ : S.obj U ≅ S.obj V) : Prop :=
  ∃ (W Q : BasedSide X) (s : S.obj V ≅ S.obj W) (s' : S.obj U ≅ S.obj Q),
    IsBendComposite S K V s ∧ IsBendComposite S K U s' ∧ AgreeOff K (φ ≪≫ s) s'

theorem IsFraction.of_agreeOff {φ : S.obj U ≅ S.obj V} {φ' : S.obj U ≅ S.obj V'}
    (h : IsFraction K φ) (hn : S.IsNatural) (hw : X.basepoint ∈ K) (h' : AgreeOff K φ φ') :
    IsFraction K φ' := by
  obtain ⟨W, Q, s, s', hs, hs', h⟩ := h
  obtain ⟨W', t, ht, h''⟩ := h'.exists_isBendComposite hn hw hs
  exact ⟨W', Q, t, s', ht, hs', (h''.symm hn).trans h⟩

/-- Steps off `K` respect the isomorphisms which are composites of bends up to more bends and a
diffeomorphism. -/
theorem isFraction_trans_iff (hn : S.IsNatural) (hc : BendsCommute S) (hK : IsClosed K)
    (hw : X.basepoint ∈ K) {P : BasedSide X → Prop} {χ : S.obj V ≅ S.obj V'}
    (hχ : S.IsCompositeOff P K χ) : frontier V'.carrier ∩ K = frontier V.carrier ∩ K ∧
      (frontier V.carrier ∩ K ⊆ {X.basepoint} → ∀ (U : BasedSide X) (φ : S.obj U ≅ S.obj V),
        IsFraction K (φ ≪≫ χ) ↔ IsFraction K φ) := by
  induction hχ with
  | refl V => exact ⟨rfl, fun _ U φ => by rw [Iso.trans_refl]⟩
  | @carry V V' d hd _ _ h hdK =>
    refine ⟨frontier_inter_eq fun x hx => ?_, fun _ U φ => ?_⟩
    · filter_upwards [eventually_inv_apply_eq (hdK x hx)] with y hy
      rw [← h]
      exact ⟨fun ⟨z, hz, hzy⟩ => by
        rwa [← hy, ← hzy, show d.inv (d.toDiffeomorph z) = z from d.inv_apply_apply z],
        fun hyV => ⟨y, hyV, (congrArg d hy).symm.trans (d.apply_inv_apply y)⟩⟩
    · have h1 : AgreeOff K φ (φ ≪≫ S.carry d hd h) := ⟨d, hd, h, hdK, rfl⟩
      exact ⟨fun h2 => h2.of_agreeOff hn hw (h1.symm hn), fun h2 => h2.of_agreeOff hn hw h1⟩
  | @bend V V' ψ β _ _ hψ _ hψK hβ =>
    have hβ : IsBendIso K β := ⟨ψ, hψ, hψK, hβ⟩
    refine ⟨hβ.frontier_inter_eq, fun hV U φ => ⟨?_, ?_⟩⟩
    · rintro ⟨W, Q, s, s', hs, hs', h⟩
      have h1 : IsBendComposite S K V (Iso.refl _ ≪≫ β) := IsBendComposite.refl.tail hw hβ
      rw [Iso.refl_trans] at h1
      exact ⟨W, Q, β ≪≫ s, s', h1.trans hs, hs', by rwa [← Iso.trans_assoc]⟩
    · rintro ⟨W, Q, s, s', hs, hs', h⟩
      obtain ⟨R, R', t, β', ht, hβ', h1⟩ := exists_square_of_isBendComposite hn hc hK hw hV hβ hs
      obtain ⟨R'', β'', hβ'', h2⟩ := h.exists_bend hn hw hβ'
      have h3 := h1.trans_left φ
      rw [← Iso.trans_assoc, ← Iso.trans_assoc] at h3
      exact ⟨R, R'', t, s' ≪≫ β'', ht, hs'.tail hw hβ'', h3.trans h2⟩
  | @symm V V' χ _ ih =>
    refine ⟨ih.1.symm, fun hV' U φ => ?_⟩
    rw [← ih.2 (ih.1 ▸ hV'), Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]
  | trans _ _ ih ih' =>
    exact ⟨ih'.1.trans ih.1, fun hV U φ => by
      rw [← Iso.trans_assoc, ih'.2 (ih.1.trans_subset hV), ih.2 hV]⟩

/-- **Loops of steps are trivial** when two composites of bends agree as soon as a diffeomorphism at
rest near the set carries the end of one to that of the other. -/
theorem isSimpleOff_of_isBendComposite (hn : S.IsNatural) (hc : BendsCommute S) (hK : IsClosed K)
    (hw : X.basepoint ∈ K) (hU : frontier U.carrier ∩ K ⊆ {X.basepoint})
    (h : ∀ ⦃V V' : BasedSide X⦄ ⦃s : S.obj U ≅ S.obj V⦄ ⦃s' : S.obj U ≅ S.obj V'⦄,
      IsBendComposite S K U s → IsBendComposite S K U s' →
        ∀ (d : BasedDiffeomorphism X X) (hd : d.IsIsotopicToId)
          (hV : d.toDiffeomorph '' V.carrier = V'.carrier), (∀ x ∈ K, ∀ᶠ y in 𝓝 x, d y = y) →
            s ≪≫ S.carry d hd hV = s') (P : BasedSide X → Prop) :
    S.IsSimpleOff P K U := fun φ hφ => by
  have h1 : IsFraction K (Iso.refl (S.obj U)) :=
    ⟨U, U, _, _, .refl, .refl, by rw [Iso.refl_trans]; exact .refl hn _⟩
  obtain ⟨V, V', s, s', hs, hs', d, hd, hV, hdK, e⟩ :=
    ((isFraction_trans_iff hn hc hK hw hφ).2 hU U _).2 h1
  rw [Iso.refl_trans, ← h hs hs' d hd hV hdK, Iso.trans_assoc] at e
  rw [← Iso.trans_refl φ, ← Iso.self_symm_id (s ≪≫ S.carry d hd hV), ← Iso.trans_assoc, e]

end FurtherProofs.FloerNaturality

end
