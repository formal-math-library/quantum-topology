import Canon.Lemmas.InfinityCat.CompactObjects.Transport
import Canon.Lemmas.InfinityCat.CompactObjects.EdgeCocone
import Canon.Lemmas.InfinityCat.CompactObjects.Pillow
import Canon.Lemmas.InfinityCat.RightAnodyne

/-!
# Eventually trivial maps of left fibrations over a filtered base

For left fibrations `p : E ⟶ F` and `π : F ⟶ K`, the map `p` is eventually trivial when every
boundary in a fibre over `k`, with a filler of its image, has a filler after transport along some
edge of `K` out of `k`.  When `K` is filtered this says that `p` becomes a trivial fibration in
the colimit of the fibres.

## Main results

* `SSet.EventuallyTrivial.of_rlp`: trivial fibrations are eventually trivial.
* `SSet.EventuallyTrivial.comp` and `SSet.EventuallyTrivial.of_comp`: composites, and two out
  of three over the base.
* `SSet.EventuallyTrivialAt.comp`, `SSet.EventuallyTrivialAt.of_comp`: these in one dimension.
* `SSet.EventuallyTrivial.of_family`: fewer than `κ` factors of a fibre product over a
  `κ`-filtered base are solved at one vertex.
-/

universe w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace SSet

variable {A B E F G K : SSet.{u}}

/-- The map `p` of left fibrations over `K` is eventually trivial: every boundary in a fibre with
a filler of its image has a filler after transport along an edge of `K`. -/
def EventuallyTrivial (p : E ⟶ F) (π : F ⟶ K) : Prop :=
  ∀ (n : ℕ) (k : K _⦋0⦌) (u : (∂Δ[n] : SSet.{u}) ⟶ E) (v : Δ[n] ⟶ F),
    u ≫ p = ∂Δ[n].ι ≫ v → v ≫ π = const k → EventuallySolvable p π ∂Δ[n].ι k u v

/-- The condition of `EventuallyTrivial` in the single dimension `n`. -/
def EventuallyTrivialAt (p : E ⟶ F) (π : F ⟶ K) (n : ℕ) : Prop :=
  ∀ (k : K _⦋0⦌) (u : (∂Δ[n] : SSet.{u}) ⟶ E) (v : Δ[n] ⟶ F),
    u ≫ p = ∂Δ[n].ι ≫ v → v ≫ π = const k → EventuallySolvable p π ∂Δ[n].ι k u v

/-- Left fibrations compose. -/
lemma leftFibrations.comp {p : E ⟶ F} {q : F ⟶ G} (hp : leftFibrations p)
    (hq : leftFibrations q) : leftFibrations (p ≫ q) :=
  (leftHornInclusions.{u}.rlp).comp_mem p q hp hq

/-- A left fibration lifts a homotopy from a lift of its initial end. -/
theorem leftFibrations.exists_homotopy_lift₀ {p : E ⟶ F} (hp : leftFibrations p)
    (H : A ⊗ Δ[1] ⟶ F) (v : A ⟶ E) (hv : v ≫ p = ι₀ ≫ H) :
    ∃ L : A ⊗ Δ[1] ⟶ E, L ≫ p = H ∧ ι₀ ≫ L = v := by
  obtain ⟨L, hL, -, h₀⟩ := hp.exists_homotopy_lift (⊥ : A.Subcomplex).ι H
    ((⊥ : A.Subcomplex).ι ▷ _ ≫ fst _ _ ≫ v) v (by ext n ⟨⟨_, hx⟩, _⟩; exact hx.elim) hv
    (by ext n ⟨_, hx⟩; exact hx.elim)
  exact ⟨L, hL, h₀⟩

namespace EventuallyTrivial

variable {p : E ⟶ F} {π : F ⟶ K}

/-- A map that lifts against the boundaries of simplices is eventually trivial. -/
theorem of_rlp (h : ∀ n, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι p) :
    EventuallyTrivial p π := fun n k u v hu hv => by
  have := h n
  have sq : CommSq u ∂Δ[n].ι p v := ⟨hu⟩
  have hs := EventuallySolvable.of_lift (i := ∂Δ[n].ι) hv sq.lift sq.fac_right
  rwa [sq.fac_left] at hs

end EventuallyTrivial

namespace EventuallyTrivialAt

variable {p : E ⟶ F} {π : F ⟶ K} {n : ℕ}

/-- Composites, in one dimension. -/
theorem comp [Quasicategory K] {q : F ⟶ G} {ρ : G ⟶ K} (hp : leftFibrations p)
    (hq : leftFibrations q) (hρ : leftFibrations ρ) (h : EventuallyTrivialAt p (q ≫ ρ) n)
    (h' : EventuallyTrivialAt q ρ n) : EventuallyTrivialAt (p ≫ q) ρ n := by
  intro k u v hu hv
  obtain ⟨k', e, H, U, hH, hH₀, hU, hU₀, w, hwi, hw⟩ :=
    h' k (u ≫ p) v (by rw [Category.assoc, hu]) hv
  obtain ⟨V, hV, hV₀⟩ := hp.exists_homotopy_lift₀ U u hU₀.symm
  refine EventuallySolvable.step (hp.comp hq) hρ hu hv e hH hH₀ (by rw [reassoc_of% hV, hU]) hV₀ ?_
  obtain ⟨k'', e', H', U', hH', hH'₀, hU', hU'₀, w', hw'i, hw'⟩ :=
    h k' (ι₁ ≫ V) w (by rw [Category.assoc, hV, hwi])
      (by rw [reassoc_of% hw, hH, Edge.ι₁_snd_toMap])
  exact ⟨k'', e', H' ≫ q, U', by rw [Category.assoc, hH'], by rw [reassoc_of% hH'₀, hw],
    by rw [reassoc_of% hU'], hU'₀, w', hw'i, by rw [reassoc_of% hw']⟩

/-- Two out of three, in one dimension: the source is trivial over the base in dimension `n` and
the target in dimension `n + 1`. -/
theorem of_comp [Quasicategory K] (hp : leftFibrations p) (hπ : leftFibrations π)
    (hE : EventuallyTrivialAt (p ≫ π) (𝟙 K) n) (hF : EventuallyTrivialAt π (𝟙 K) (n + 1)) :
    EventuallyTrivialAt p π n := by
  intro k u v hu hv
  obtain ⟨k₁, e₁, H₀, U, hH₀, -, hU, hU₀, w, hwi, hw⟩ :=
    hE k u (const k) (by rw [reassoc_of% hu, hv]) (Category.comp_id _)
  rw [Category.comp_id] at hH₀
  rw [hH₀] at hw hU
  obtain ⟨H, hH, hHi, hHv⟩ := hπ.exists_homotopy_lift ∂Δ[n].ι (snd _ _ ≫ e₁.toMap) (U ≫ p) v
    (by rw [Category.assoc, hU])
    (by rw [hv, Edge.ι₀_snd_toMap]) (by rw [reassoc_of% hU₀, hu])
  refine EventuallySolvable.step hp hπ hu hv e₁ hH hHv hHi.symm hU₀ ?_
  have hvk : (ι₁ ≫ H) ≫ π = const k₁ := by rw [Category.assoc, hH, Edge.ι₁_snd_toMap]
  have hwk : w ≫ p ≫ π = const k₁ := by rw [hw, Edge.ι₁_snd_toMap]
  have hvw : ∂Δ[n].ι ≫ ι₁ ≫ H = ∂Δ[n].ι ≫ w ≫ p := by
    rw [reassoc_of% hwi, ← hHi, ι₁_comp_assoc]
  let c : Fin (n + 2) := (Fin.last n).castSucc
  obtain ⟨h₀, h₀f, h₀g⟩ := exists_pillow (Z := Δ[1]) (fst _ _ ≫ ι₁ ≫ H) (fst _ _ ≫ w ≫ p)
    (by rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, hvw])
  obtain ⟨k₂, e₂, H', V, hH', -, hV, hV₀, T, hTi, hT⟩ := hF k₁ (ι₀ ≫ h₀) (const k₁)
    (by
      refine boundary.hom_ext fun j => ?_
      rw [Category.assoc, ← ι₀_comp_assoc]
      by_cases hj : j = c
      · subst hj
        rw [reassoc_of% h₀f, ι₀_fst_assoc, ← Category.assoc ι₁, hvk, comp_const, comp_const]
      · rw [reassoc_of% (h₀g j hj), whiskerRight_fst_assoc, ι₀_fst_assoc, hwk, comp_const,
          comp_const, comp_const])
    (Category.comp_id _)
  rw [Category.comp_id] at hH'
  rw [hH'] at hV hT
  -- transports of the solution over `k₁` and of the filler, with equal boundaries
  obtain ⟨W, hW, hW₀⟩ := (hp.comp hπ).exists_transport_along w hwk e₂
  obtain ⟨Hv, hHv₁, hHvi, hHv₀⟩ := hπ.exists_homotopy_lift ∂Δ[n].ι (snd _ _ ≫ e₂.toMap)
    ((∂Δ[n].ι ▷ _) ≫ W ≫ p) (ι₁ ≫ H)
    (by rw [Category.assoc, Category.assoc, hW]) (by rw [hvk, Edge.ι₀_snd_toMap])
    (by rw [ι₀_comp_assoc, reassoc_of% hW₀, hvw])
  obtain ⟨h₁, h₁f, h₁g⟩ := exists_pillow Hv (W ≫ p) hHvi
  have hh₁ : h₁ ≫ π = (∂Δ[n + 1].ι ▷ _) ≫ snd _ _ ≫ e₂.toMap := by
    rw [whiskerRight_snd_assoc]
    refine pillow_hom_ext fun j => ?_
    by_cases hj : j = c
    · subst hj
      rw [reassoc_of% h₁f, hHv₁, whiskerRight_snd_assoc]
    · rw [reassoc_of% (h₁g j hj), hW, whiskerRight_snd_assoc, whiskerRight_snd_assoc]
  obtain ⟨T', hT'i, hT'⟩ := SolvedAlong.transfer (H₁ := snd _ _ ≫ e₂.toMap)
    (H₂ := snd _ _ ≫ e₂.toMap) (U₁ := V) (U₂ := h₁) hπ
    ((leftHornInclusions.{u}.rlp).id_mem K)
    (Edge.CompStruct.compId e₂) ⟨T, hTi, hT⟩ (Category.comp_id _) (Category.comp_id _) rfl hV
    hh₁ (by
      rw [hV₀]
      refine boundary.hom_ext fun j => ?_
      rw [← ι₀_comp_assoc, ← ι₀_comp_assoc]
      by_cases hj : j = c
      · subst hj
        rw [h₀f, h₁f, ι₀_fst_assoc, hHv₀]
      · rw [h₀g j hj, h₁g j hj, ι₀_comp_assoc, ι₀_comp_assoc, ι₀_fst_assoc, reassoc_of% hW₀])
  have hface : stdSimplex.δ c ≫ T' = ι₁ ≫ Hv := by
    rw [← boundary.ι_ι c, Category.assoc, hT'i, ← ι₁_comp_assoc, h₁f]
  have hc : c < Fin.last (n + 1) := Fin.castSucc_lt_last _
  have sq : CommSq (Λ[n + 1, c].ι ≫ stdSimplex.σ (Fin.last n) ≫ ι₁ ≫ W) Λ[n + 1, c].ι p T' :=
    ⟨horn.hom_ext _ _ fun j hj => by
      have e : horn.ι c j hj ≫ (Λ[n + 1, c].ι ≫ stdSimplex.σ (Fin.last n) ≫ ι₁ ≫ W) ≫ p =
          horn.ι c j hj ≫ Λ[n + 1, c].ι ≫ T' := by
        rw [Category.assoc, horn.ι_ι_assoc, horn.ι_ι_assoc, ← boundary.ι_ι_assoc j (h := T'), hT'i]
        conv_rhs => rw [← ι₁_comp_assoc, h₁g j hj, ι₁_comp_assoc]
        simp only [Category.assoc]
      have e' := congrArg yonedaEquiv e
      rw [yonedaEquiv_comp, yonedaEquiv_comp, horn.yonedaEquiv_ι] at e'
      exact e'⟩
  have hlift : HasLiftingProperty (Λ[n + 1, c] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι p :=
    hp _ (leftHornInclusions.intro c hc)
  refine ⟨k₂, e₂, Hv, (∂Δ[n].ι ▷ _) ≫ W, hHv₁, hHv₀, by rw [Category.assoc, hHvi], ?_,
    stdSimplex.δ c ≫ sq.lift, ?_, by rw [Category.assoc, sq.fac_right, hface]⟩
  · rw [ι₀_comp_assoc, hW₀, hwi]
  · have hmem : Subcomplex.range (∂Δ[n].ι ≫ stdSimplex.δ c) ≤ Λ[n + 1, c] := by
      rintro m _ ⟨⟨s, hs⟩, rfl⟩
      rw [mem_horn_iff]
      obtain ⟨a, ha⟩ := not_forall.1 hs
      intro h
      obtain ⟨i, hi⟩ | h' := (Set.eq_univ_iff_forall.1 h) (c.succAbove a)
      · exact ha ⟨i, Fin.succAbove_right_injective hi⟩
      · exact Fin.succAbove_ne c a h'
    have hσ : stdSimplex.δ c ≫ stdSimplex.σ (Fin.last n) = 𝟙 (Δ[n] : SSet.{u}) :=
      CosimplicialObject.δ_comp_σ_self _
    rw [← Category.assoc, ← Subfunctor.lift_ι (∂Δ[n].ι ≫ stdSimplex.δ c) hmem, Category.assoc,
      sq.fac_left, Subfunctor.lift_ι_assoc, Category.assoc, reassoc_of% hσ, ι₁_comp_assoc]

end EventuallyTrivialAt

namespace EventuallyTrivial

variable {p : E ⟶ F} {π : F ⟶ K}

/-- Eventually trivial maps compose. -/
theorem comp [Quasicategory K] {q : F ⟶ G} {ρ : G ⟶ K} (hp : leftFibrations p)
    (hq : leftFibrations q) (hρ : leftFibrations ρ) (h : EventuallyTrivial p (q ≫ ρ))
    (h' : EventuallyTrivial q ρ) : EventuallyTrivial (p ≫ q) ρ :=
  fun n => EventuallyTrivialAt.comp hp hq hρ (h n) (h' n)

/-- Two out of three: if the source and the target are eventually trivial over the base, so is
the map between them. -/
theorem of_comp [Quasicategory K] (hp : leftFibrations p) (hπ : leftFibrations π)
    (hE : EventuallyTrivial (p ≫ π) (𝟙 K)) (hF : EventuallyTrivial π (𝟙 K)) :
    EventuallyTrivial p π :=
  fun n => EventuallyTrivialAt.of_comp hp hπ (hE n) (hF (n + 1))

/-- A fibre product of fewer than `κ` eventually trivial maps, taken over the base `F`, is
eventually trivial when the base of all is `κ`-filtered. -/
theorem of_family {κ : Cardinal.{w}} (hK : IsCardinalFiltered κ K) (hκ : κ.IsRegular) {ι : Type v}
    (hι : HasCardinalLT ι κ) {E' F' : ι → SSet.{u}} (p' : ∀ c, E' c ⟶ F' c)
    (π' : ∀ c, F' c ⟶ K) (f : ∀ c, F ⟶ F' c) (g : ∀ c, E ⟶ E' c)
    (hfπ : ∀ c, f c ≫ π' c = π) (hgp : ∀ c, g c ≫ p' c = p ≫ f c)
    (hex : ∀ {Z : SSet.{u}} (a : Z ⟶ F) (b : ∀ c, Z ⟶ E' c),
      (∀ c, b c ≫ p' c = a ≫ f c) → ∃ h : Z ⟶ E, h ≫ p = a ∧ ∀ c, h ≫ g c = b c)
    (hext : ∀ {Z : SSet.{u}} (h h' : Z ⟶ E), h ≫ p = h' ≫ p →
      (∀ c, h ≫ g c = h' ≫ g c) → h = h')
    (hp : leftFibrations p) (hπ : leftFibrations π) (hp' : ∀ c, leftFibrations (p' c))
    (hπ' : ∀ c, leftFibrations (π' c)) (h : ∀ c, EventuallyTrivial (p' c) (π' c)) :
    EventuallyTrivial p π := by
  intro n k u v hu hv
  have key := fun c => h c n k (u ≫ g c) (v ≫ f c)
    (by rw [Category.assoc, hgp, reassoc_of% hu]) (by rw [Category.assoc, hfπ, hv])
  choose y e H U hH hH₀ hU hU₀ hs using key
  obtain ⟨z, e', l, hl⟩ := hK.exists_cocone_star hκ hι k y e
  obtain ⟨H', U', hH', hH'₀, hU', hU'₀⟩ := exists_transports hp hπ hu hv e'
  have hw := fun c => (hs c).transfer (hp' c) (hπ' c) (hl c).some (H₂ := H' ≫ f c)
    (U₂ := U' ≫ g c) (hH c) (by rw [Category.assoc, hfπ, hH'])
    (by rw [hH₀, reassoc_of% hH'₀]) (hU c)
    (by rw [Category.assoc, hgp, reassoc_of% hU'])
    (by rw [hU₀, reassoc_of% hU'₀])
  choose w hwi hwp using hw
  obtain ⟨W, hWp, hWg⟩ := hex (ι₁ ≫ H') w fun c => by rw [hwp, Category.assoc]
  refine ⟨z, e', H', U', hH', hH'₀, hU', hU'₀, W, hext _ _ ?_ fun c => ?_, hWp⟩
  · rw [Category.assoc, hWp, Category.assoc, hU', ι₁_comp_assoc]
  · rw [Category.assoc, hWg, hwi, Category.assoc]

end EventuallyTrivial

end SSet
