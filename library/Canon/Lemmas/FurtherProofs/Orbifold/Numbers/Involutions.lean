/-
The moves of the quotient of a closed manifold by involutions.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double

/-!
# Quotients by involutions

The quotient of a closed manifold by at most four involutions is the manifold itself, its quotient
by one involution or that by two involutions which commute and have no common fixed points.

## Main definition

* `FurtherProofs.Orbifold.IsInvolution m`: the move is an involution of the manifold which moves
  the regular points.

## Main result

* `FurtherProofs.Orbifold.IsInvolutive.exists_involutions`: the three cases.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {s : Finset (Move I X)} {e m n : Move I X}

/-- The move `m` is an involution of the manifold which moves the regular points. -/
structure IsInvolution (m : Move I X) : Prop where
  source_eq : (move m).source = univ
  move_move (y : Cover I X) : move m (move m y) = y
  move_ne {y : Cover I X} : y ∈ regular → move m y ≠ y

/-- The product of two of the involutions is a third one. -/
private theorem exists_move_move_eq (hs : IsUniformized (univ : Set (Cover I X)) s)
    (hs' : ∀ m ∈ s, Involutive (move m : Cover I X → Cover I X)) (hes : e ∈ s)
    (he : ∀ y, move e y = y) (hm : m ∈ s) (hn : n ∈ s) (hme : m ≠ e) (hne : n ≠ e) (hmn : m ≠ n)
    {y : Cover I X} (hy : y ∈ regular) :
    ∃ k ∈ s, k ≠ e ∧ k ≠ m ∧ k ≠ n ∧ move m (move n y) = move k y := by
  have hn' := (move_mem_regular_iff n (hs.subset_source hn (mem_univ y))).2 hy
  obtain ⟨k, hk, h⟩ := hs.surjOn (mem_univ y) (a := move m (move n y)) ⟨mem_univ _,
    (proj_move m (hs.subset_source hm (mem_univ _))).trans
      (proj_move n (hs.subset_source hn (mem_univ y)))⟩
  refine ⟨k, hk, ?_, ?_, ?_, h.symm⟩
  · rintro rfl
    refine hmn (hs.injOn (mem_univ y) hy hm hn ?_)
    exact (congrArg (move m) ((he y).symm.trans h)).trans (hs' m hm _)
  · rintro rfl
    exact hne (hs.injOn (mem_univ y) hy hn hes (((hs' k hk).injective h).symm.trans (he y).symm))
  · rintro rfl
    exact hme (hs.injOn (mem_univ _) hn' hm hes (h.symm.trans (he _).symm))

variable [I.Boundaryless]

/-- Two of the involutions have no common fixed points. -/
private theorem move_ne_of_eq (hd : IsLocallyDouble I X)
    (hs : IsUniformized (univ : Set (Cover I X)) s) (hes : e ∈ s) (he : ∀ y, move e y = y)
    (hm : m ∈ s) (hn : n ∈ s) (hme : m ≠ e) (hne : n ≠ e) (hmn : m ≠ n) {y : Cover I X}
    (hy : move m y = y) : move n y ≠ y := by
  intro hy'
  obtain ⟨W, hW, h⟩ := hd y
  have hc {k : Move I X} (hk : k ∈ s) (hy : move k y = y) : ∀ᶠ z in 𝓝 y, move k z ∈ W :=
    ((move k).continuousAt (hs.subset_source hk (mem_univ y))).eventually (by rwa [hy])
  obtain ⟨z, hz, hze, hzm, hzn⟩ := dense_regular.inter_nhds_nonempty
    ((hc hes (he y)).and ((hc hm hy).and (hc hn hy')))
  have hz' {k l : Move I X} (hk : k ∈ s) (hl : l ∈ s) (hkl : k ≠ l) : move k z ≠ move l z :=
    fun h => hkl (hs.injOn (mem_univ z) hz hk hl h)
  have hp {k : Move I X} (hk : k ∈ s) : proj (move k z) = proj (move e z) :=
    (proj_move k (hs.subset_source hk (mem_univ z))).trans (congrArg proj (he z)).symm
  have h1 : {move e z, move m z, move n z} ⊆ W ∩ proj ⁻¹' {proj (move e z)} :=
    insert_subset ⟨hze, rfl⟩ (pair_subset ⟨hzm, hp hm⟩ ⟨hzn, hp hn⟩)
  replace h1 := (encard_le_encard h1).trans (h _ hze)
  rw [encard_eq_three.2 ⟨_, _, _, hz' hes hm hme.symm, hz' hes hn hne.symm, hz' hm hn hmn, rfl⟩]
    at h1
  exact absurd h1 (by norm_num)

/-- **The quotient of a closed manifold by involutions** is the manifold itself, its quotient by one
involution or that by two involutions which commute and have no common fixed points. -/
theorem IsInvolutive.exists_involutions (I : ModelWithCorners ℝ E H) [I.Boundaryless] (X : Type*)
    [TopologicalSpace X] [OrbifoldSpace I X] [IsInvolutive I X] :
    ∃ (s : Finset (Move I X)) (e : Move I X), IsUniformized (univ : Set (Cover I X)) s ∧ e ∈ s ∧
      (∀ y, move e y = y) ∧
      ((s.card = 1 ∧ ∀ k ∈ s, k = e) ∨
        (s.card = 2 ∧ ∃ m, (∀ k ∈ s, k = e ∨ k = m) ∧ IsInvolution m) ∨
        s.card = 4 ∧ ∃ σ τ ρ, (∀ k ∈ s, k = e ∨ k = σ ∨ k = τ ∨ k = ρ) ∧
          (IsInvolution σ ∧ IsInvolution τ ∧ IsInvolution ρ) ∧
          (∀ y, move σ (move τ y) = move ρ y) ∧ (∀ y, move τ (move σ y) = move ρ y) ∧
          ∀ y, move σ y = y → move τ y ≠ y) := by
  classical
  obtain ⟨s, hs, hs4, hs', e, hes, he⟩ := IsInvolutive.exists_isUniformized (I := I) (X := X)
  rcases (regular : Set (Cover I X)).eq_empty_or_nonempty with hr | ⟨y₀, hy₀⟩
  · have : IsEmpty (Cover I X) :=
      not_nonempty_iff.1 fun h => (dense_regular.nonempty_iff.2 h).ne_empty hr
    exact ⟨{e}, e, ⟨isOpen_univ, fun _ y => isEmptyElim y, fun _ y => isEmptyElim y,
      fun {y} => isEmptyElim y, fun {y} => isEmptyElim y⟩, by simp, he, .inl (by simp)⟩
  refine ⟨s, e, hs, hes, he, ?_⟩
  have h1 := Finset.card_erase_add_one hes
  have h2 {k : Move I X} (hk : k ∈ s) : k = e ∨ k ∈ s.erase e :=
    or_iff_not_imp_left.2 fun h => Finset.mem_erase.2 ⟨h, hk⟩
  have h3 {k : Move I X} (hk : k ∈ s.erase e) : IsInvolution k :=
    have hk := Finset.mem_erase.1 hk
    ⟨eq_univ_of_univ_subset (hs.subset_source hk.2), hs' k hk.2, fun {y} hy h =>
      hk.1 (hs.injOn (mem_univ y) hy hk.2 hes (h.trans (he y).symm))⟩
  have h4 : (s.erase e).card ≤ 3 := by omega
  interval_cases h : (s.erase e).card
  · exact .inl ⟨h1.symm, fun k hk => (h2 hk).resolve_right fun h' => by
      simp [Finset.card_eq_zero.1 h] at h'⟩
  · obtain ⟨m, hm⟩ := Finset.card_eq_one.1 h
    exact .inr (.inl ⟨h1.symm, m, fun k hk => (h2 hk).imp_right fun h' =>
      Finset.mem_singleton.1 (hm ▸ h'), h3 (by simp [hm])⟩)
  · obtain ⟨m, n, hmn, h5⟩ := Finset.card_eq_two.1 h
    have hm := Finset.mem_erase.1 (show m ∈ s.erase e by simp [h5])
    have hn := Finset.mem_erase.1 (show n ∈ s.erase e by simp [h5])
    obtain ⟨k, hk, hke, hkm, hkn, -⟩ :=
      exists_move_move_eq hs hs' hes he hm.2 hn.2 hm.1 hn.1 hmn hy₀
    have h6 := (h2 hk).resolve_left hke
    simp [h5, hkm, hkn] at h6
  · obtain ⟨σ, τ, ρ, hστ, -, -, h5⟩ := Finset.card_eq_three.1 h
    have hσ' : σ ∈ s.erase e := by simp [h5]
    have hτ' : τ ∈ s.erase e := by simp [h5]
    have hρ' : ρ ∈ s.erase e := by simp [h5]
    have hσ := Finset.mem_erase.1 hσ'
    have hτ := Finset.mem_erase.1 hτ'
    have h6 (k : Move I X) (hk : k ∈ s) : k = e ∨ k = σ ∨ k = τ ∨ k = ρ :=
      (h2 hk).imp_right fun h' => by simpa [h5] using h'
    have hc {k : Move I X} (hk : k ∈ s.erase e) : Continuous (move k : Cover I X → Cover I X) :=
      continuousOn_univ.1 ((h3 hk).source_eq ▸ (move k).continuousOn)
    refine .inr (.inr ⟨h1.symm, σ, τ, ρ, h6, ⟨h3 hσ', h3 hτ', h3 hρ'⟩,
      congrFun (((hc hσ').comp (hc hτ')).ext_on dense_regular (hc hρ') fun y hy => ?_),
      congrFun (((hc hτ').comp (hc hσ')).ext_on dense_regular (hc hρ') fun y hy => ?_), fun y =>
        move_ne_of_eq IsInvolutive.isLocallyDouble hs hes he hσ.2 hτ.2 hσ.1 hτ.1 hστ⟩)
    · obtain ⟨k, hk, hke, hkσ, hkτ, h7⟩ :=
        exists_move_move_eq hs hs' hes he hσ.2 hτ.2 hσ.1 hτ.1 hστ hy
      obtain rfl := (((h6 k hk).resolve_left hke).resolve_left hkσ).resolve_left hkτ
      exact h7
    · obtain ⟨k, hk, hke, hkτ, hkσ, h7⟩ :=
        exists_move_move_eq hs hs' hes he hτ.2 hσ.2 hτ.1 hσ.1 hστ.symm hy
      obtain rfl := (((h6 k hk).resolve_left hke).resolve_left hkσ).resolve_left hkτ
      exact h7

end FurtherProofs.Orbifold
