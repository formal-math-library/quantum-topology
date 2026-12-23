import Canon.Lemmas.Checks.DouglasReutter.WeightsNonzero
import Canon.Lemmas.Links2.Proofs.DouglasReutter.MoveHalves
import Canon.Published2.DouglasReutter.MoveInvariance

/-!
# The local identity of a bistellar move

In the proof that the state sum of Douglas and Reutter is an invariant, a bistellar move needs the
identity `DouglasReutter.Locality.IsLocalIdentity`: the two halves of the boundary of the 5-simplex
have the same sum over the labels of their interior simplices.  The official form of this statement
is `Published2.DouglasReutter.IsMoveInvariant`, with arbitrary vectors at the tetrahedra of the
common boundary.

## Main results

* `Published2.Links.LocalStateSum.relativeStateSum_eq_of_bases`: it is enough to compare the halves
  on basis vectors.
* `Published2.Links.LocalStateSum.isLocalIdentity_compl_iff`: the two statements are equivalent.
-/

open CategoryTheory Bicategory SemistrictMonoidal PreAbstractSimplicialComplex
open Geometry.SimplicialComplex DouglasReutter DouglasReutter.Locality
open Published2.DouglasReutter (OrdSimplex posBasis dualVector Representatives
  isBoundaryPair_omittingFaces relativeStateSum restrict IsMoveInvariant)

universe w' w v u u₁

namespace Published2.Links.LocalStateSum

variable {B : Type u} [Bicategory.{w, v} B] [Bicategory.Strict B] [∀ a b : B, Preadditive (a ⟶ b)]
  {M : SemistrictMonoidal B} {k : Type w'} [Field k] [∀ a b : B, Linear k (a ⟶ b)] [IsAlgClosed k]
  (h : M.IsPrefusion k) {P : M.PlanarPivotal} (S : Pivotal P)

/-- Linear maps on the negative associator space that agree on the dual vectors are equal. -/
theorem linearMap_ext_dualVector {V : Type u₁} [LinearOrder V] {K : PreAbstractSimplicialComplex V}
    {Γ : State M K} {κ : K.OrdTetrahedron} {F G : Γ.AssocSpace false κ →ₗ[k] k}
    (hFG : ∀ i, F (dualVector h S Γ κ i) = G (dualVector h S Γ κ i)) : F = G := by
  have := Published2.DouglasReutter.isPerfPair_pairing h S Γ κ
  exact ((posBasis h Γ κ).dualBasis.map (Γ.pairing h S κ).toPerfPair.symm).ext fun i => by
    rw [Module.Basis.map_apply, Module.Basis.coe_dualBasis]
    exact hFG i

variable {A : Finset (Fin 6)} {ρ : Palette M} {R : Choice ρ (Fin 6)} {ω : Representatives M (Fin 6)}

/-- The two halves of a move have the same state sum on all vectors at the boundary tetrahedra if
they have the same on basis vectors and their dual vectors. -/
theorem relativeStateSum_eq_of_bases (hω : IsChoiceOf R ω)
    (hA : omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ =
      omittingFaces Finset.univ Aᶜ ⊓ omittingFaces Finset.univ Aᶜᶜ)
    {Γ₀ : State M (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ)}
    (H : ∀ c : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ)),
      relativeStateSum h S ω (halfOrientation A) (isBoundaryPair_omittingFaces A rfl) Γ₀
          (fun κ => posBasis h Γ₀ κ (c κ)) (fun κ => dualVector h S Γ₀ κ (c κ)) =
        relativeStateSum h S ω (halfOrientation Aᶜ).reverse (isBoundaryPair_omittingFaces Aᶜ hA) Γ₀
          (fun κ => posBasis h Γ₀ κ (c κ)) fun κ => dualVector h S Γ₀ κ (c κ))
    (x : ∀ κ, Γ₀.AssocSpace true κ) (y : ∀ κ, Γ₀.AssocSpace false κ) :
    relativeStateSum h S ω (halfOrientation A) (isBoundaryPair_omittingFaces A rfl) Γ₀ x y =
      relativeStateSum h S ω (halfOrientation Aᶜ).reverse (isBoundaryPair_omittingFaces Aᶜ hA) Γ₀
        x y := by
  classical
  have : Finite (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).OrdTetrahedron :=
    .of_injective (fun κ => (OrdSimplex.tetrahedron κ).support)
      (OrdSimplex.support_injective.comp fun _ _ => by simp)
  have := Fintype.ofFinite
    (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).OrdTetrahedron
  suffices main : ∀ (T : Finset
      (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).OrdTetrahedron)
      (x : ∀ κ, Γ₀.AssocSpace true κ) (y : ∀ κ, Γ₀.AssocSpace false κ),
      (∀ κ ∉ T, ∃ i, x κ = posBasis h Γ₀ κ i ∧ y κ = dualVector h S Γ₀ κ i) →
      relativeStateSum h S ω (halfOrientation A) (isBoundaryPair_omittingFaces A rfl) Γ₀ x y =
        relativeStateSum h S ω (halfOrientation Aᶜ).reverse (isBoundaryPair_omittingFaces Aᶜ hA) Γ₀
          x y from main Finset.univ x y fun κ hκ => absurd (Finset.mem_univ κ) hκ
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro x y hxy
    choose c hx hy using fun κ => hxy κ (Finset.notMem_empty κ)
    rw [funext hx, funext hy]
    exact H c
  | insert κ T hκ ih =>
    intro x y hxy
    obtain ⟨s, ⟨ξ, hξ, hu⟩, ν, hν, hu'⟩ := exists_hasRole κ
    obtain ⟨F, hF⟩ := exists_linearMap_relativeStateSum h S (halfOrientation A)
      (isBoundaryPair_omittingFaces A rfl) hω x y κ
      (notMem_faces_inf (Published2.DouglasReutter.card_support_fourSimplex ξ)) hu hξ
    obtain ⟨G, hG⟩ := exists_linearMap_relativeStateSum h S (halfOrientation Aᶜ).reverse
      (isBoundaryPair_omittingFaces Aᶜ hA) hω x y κ
      (notMem_faces_inf (Published2.DouglasReutter.card_support_fourSimplex ν)) hu' hν
    have hi (i) : F (pick (posBasis h Γ₀ κ i) (dualVector h S Γ₀ κ i) s) =
        G (pick (posBasis h Γ₀ κ i) (dualVector h S Γ₀ κ i) s) := by
      rw [← hF, ← hG]
      refine ih _ _ fun κ' hκ' => ?_
      rcases eq_or_ne κ' κ with rfl | hne
      · exact ⟨i, Function.update_self .., Function.update_self ..⟩
      · rw [Function.update_of_ne hne, Function.update_of_ne hne]
        exact hxy κ' fun hm => (Finset.mem_insert.1 hm).elim hne hκ'
    have hFG : F = G := by
      cases s with
      | true => exact (posBasis h Γ₀ κ).ext hi
      | false => exact linearMap_ext_dualVector h S hi
    rw [← Function.update_eq_self κ x, ← Function.update_eq_self κ y, hF, hG, hFG]

/-- The faces of a half outside the common boundary, which `DouglasReutter.Locality.interiorFaces`
lists, with the empty set for `A` the set of all vertices. -/
theorem mem_erase_interiorFaces_iff {L : PreAbstractSimplicialComplex (Fin 6)}
    (hL : L = omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ) (s : Finset (Fin 6)) :
    s ∈ (interiorFaces Aᶜ A).erase ∅ ↔ s ∈ (omittingFaces Finset.univ A).faces ∧ s ∉ L.faces := by
  subst hL
  rw [interiorFaces, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset,
    Finset.union_comm, Finset.union_compl, Finset.not_subset, ← Finset.nonempty_iff_ne_empty]
  constructor
  · rintro ⟨hs, hu, hA, hn⟩
    exact ⟨⟨hs, hu, hn⟩, fun ⟨_, _, _, b, hb, hbs⟩ => hbs (hA hb)⟩
  · rintro ⟨hI, hn⟩
    exact ⟨hI.1, hI.2.1, fun b hb => by_contra fun hbs => hn ⟨hI, hI.1, hI.2.1, b, hb, hbs⟩,
      hI.2.2⟩

/-- The empty set does not contribute to the state sum. -/
theorem complexSum_erase_empty {V : Type*} [LinearOrder V] (R : Choice ρ V) (σ : Finset V → ℤˣ)
    (D : Finset (Finset V)) (f : Finset V → Label ρ k) :
    complexSum h S R σ (D.erase ∅) f = complexSum h S R σ D f := by
  have hl : labelled (D.erase ∅) = labelled D := by
    rw [labelled, labelled, Finset.filter_erase, Finset.erase_eq_of_notMem]
    simp
  rw [complexSum, complexSum, hl]
  exact sumOver_congr fun g _ => Finset.prod_erase D rfl

section Half

variable {L : PreAbstractSimplicialComplex (Fin 6)} {Γ₀ : State M L} {hΓ₀ : UsesPalette Γ₀ ρ}
  {c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))} {f₀ : Finset (Fin 6) → Label ρ k}

/-- The state sum of the first half of a move, with the orientation of the boundary of the
5-simplex. -/
theorem complexSum_interiorFaces_compl
    (hL : L = omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ) (hω : IsChoiceOf R ω)
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) (hΓ₀ω : ω.Contains Γ₀) :
    complexSum h S R (fun s => ∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ)) (interiorFaces Aᶜ A) f₀ =
      relativeStateSum h S ω (halfOrientation A) (isBoundaryPair_omittingFaces A hL) Γ₀
        (fun κ => posBasis h Γ₀ κ (c₀ κ)) fun κ => dualVector h S Γ₀ κ (c₀ κ) := by
  rw [← complexSum_erase_empty]
  refine complexSum_eq_relativeStateSum h S _ _ (mem_erase_interiorFaces_iff hL) (fun ξ => ?_) hω
    hf₀ hΓ₀ω
  obtain ⟨a, -, ha⟩ := exists_toFun_eq ξ
  rw [orderSign_restrict ha, support_eq_erase ha, Finset.compl_erase, Finset.compl_univ,
    insert_empty_eq, Finset.prod_singleton]
  exact (by decide : ∀ a : Fin 6, (-1 : ℤˣ) ^ (a : ℕ) = 1 ↔ (-1 : ℤ) ^ (a : ℕ) = 1) a

/-- The state sum of the second half of a move, with the opposite orientation. -/
theorem complexSum_interiorFaces_reverse
    (hL : L = omittingFaces Finset.univ Aᶜ ⊓ omittingFaces Finset.univ Aᶜᶜ) (hω : IsChoiceOf R ω)
    (hf₀ : IsLabelling hΓ₀ c₀ f₀) (hΓ₀ω : ω.Contains Γ₀) :
    complexSum h S R (fun s => -∏ i ∈ sᶜ, (-1 : ℤˣ) ^ (i : ℕ)) (interiorFaces A Aᶜ) f₀ =
      relativeStateSum h S ω (halfOrientation Aᶜ).reverse (isBoundaryPair_omittingFaces Aᶜ hL) Γ₀
        (fun κ => posBasis h Γ₀ κ (c₀ κ)) fun κ => dualVector h S Γ₀ κ (c₀ κ) := by
  rw [← complexSum_erase_empty]
  have hD := mem_erase_interiorFaces_iff hL
  rw [compl_compl] at hD
  refine complexSum_eq_relativeStateSum h S _ _ hD (fun ξ => ?_) hω hf₀ hΓ₀ω
  obtain ⟨a, -, ha⟩ := exists_toFun_eq ξ
  rw [support_eq_erase ha, Finset.compl_erase, Finset.compl_univ, insert_empty_eq,
    Finset.prod_singleton]
  exact ((by decide : ∀ a : Fin 6, -(-1 : ℤˣ) ^ (a : ℕ) = 1 ↔ -(-1 : ℤ) ^ (a : ℕ) = 1) a).trans
    (by rw [← orderSign_restrict ha]; rfl)

end Half

/-- A face of the common boundary has at most four vertices. -/
theorem card_le_four {s : Finset (Fin 6)}
    (hs : s ∈ (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).faces) :
    s.card ≤ 4 := by
  obtain ⟨⟨-, -, a, ha, has⟩, -, -, b, hb, hbs⟩ := hs
  have hab : a ≠ b := fun h => Finset.mem_compl.1 hb (h ▸ ha)
  have h : ({a, b} : Finset (Fin 6)) ⊆ sᶜ := by simp [Finset.insert_subset_iff, has, hbs]
  have h2 := Finset.card_le_card h
  rw [Finset.card_pair hab, Finset.card_compl, Fintype.card_fin] at h2
  omega

/-- The faces of the common boundary. -/
theorem mem_boundaryFaces_iff {s : Finset (Fin 6)} (hs : s.Nonempty) :
    s ∈ boundaryFaces Aᶜ Aᶜᶜ ↔
      s ∈ (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).faces := by
  rw [boundaryFaces, compl_compl, Finset.mem_filter, Finset.mem_powerset, Finset.union_comm,
    Finset.union_compl, Finset.not_subset, Finset.not_subset]
  exact ⟨fun h => ⟨⟨hs, h.1, h.2.2⟩, hs, h.1, h.2.1⟩, fun h => ⟨h.1.2.1, h.2.2.2, h.1.2.2⟩⟩

/-- In characteristic zero no weight of a boundary simplex is zero. -/
theorem weight_ne_zero [CharZero k]
    {Γ₀ : State M (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ)}
    {hΓ₀ : UsesPalette Γ₀ ρ} {c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))}
    {f₀ : Finset (Fin 6) → Label ρ k} (hω : IsChoiceOf R ω) (hf₀ : IsLabelling hΓ₀ c₀ f₀)
    (hΓ₀ω : ω.Contains Γ₀) {s : Finset (Fin 6)} (hs : s ∈ boundaryFaces Aᶜ Aᶜᶜ) :
    weight h S R 1 f₀ s ≠ 0 := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact one_ne_zero
  have hL := (mem_boundaryFaces_iff hne).1 hs
  obtain ⟨t, rfl⟩ := OrdSimplex.exists_support_eq hL ((card_le_four hL).trans (by norm_num))
  obtain ⟨hobj, hhom⟩ := (contains_iff hω).1 hΓ₀ω
  have hn (ξ : (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).OrdFourSimplex) :
      False :=
    notMem_faces_inf (Published2.DouglasReutter.card_support_fourSimplex ξ)
      (OrdSimplex.support_mem _)
  rw [weight_support h S ((halfOrientation A).restrict fun t ht => by
    obtain ⟨u, hu, rfl⟩ := exists_image_single_eq_of_mem_faces_onFinsupp ht
    exact (image_single_mem_faces_onFinsupp _ u).2 hu.1) hf₀ hobj hhom fun ξ => (hn ξ).elim]
  cases t with
  | vertex v => exact inv_ne_zero (Checks.DouglasReutterWeights.dim_ne_zero (P := P) h)
  | edge e => exact inv_ne_zero (Checks.DouglasReutterWeights.simpleDim_ne_zero h S _)
  | triangle t =>
    have := Γ₀.simple_hom t
    exact h.dim_ne_zero S (Γ₀.hom t)
  | tetrahedron κ => exact one_ne_zero
  | fourSimplex ξ => exact (hn ξ).elim

/-- The state sum with boundary of a state with other labels than the chosen ones is zero. -/
theorem relativeStateSum_eq_zero {V : Type u₁} [LinearOrder V]
    {K L : PreAbstractSimplicialComplex V}
    (ω : Representatives M V) (oK : K.realization.Orientation 4)
    (hK : Published2.DouglasReutter.IsBoundaryPair K L) {Γ₀ : State M L} (hΓ₀ : ¬ω.Contains Γ₀)
    (x : ∀ κ, Γ₀.AssocSpace true κ) (y : ∀ κ, Γ₀.AssocSpace false κ) :
    relativeStateSum h S ω oK hK Γ₀ x y = 0 := by
  have : IsEmpty {Γ : State M K // ω.Contains Γ ∧ restrict Γ hK.le = Γ₀} := by
    refine ⟨fun ⟨Γ, hΓ, hr⟩ => hΓ₀ (hr ▸ ⟨fun e => hΓ.1 ⟨e.1, e.2.1, hK.le e.2.2⟩, fun t =>
      hΓ.2 ⟨t.1, t.2.1, t.2.2.1, hK.le t.2.2.2⟩⟩)⟩
  exact finsum_of_isEmpty _

/-- Labels that fit on the common boundary of the two halves are those of a state. -/
theorem exists_state_of_boundaryFaces (hω : IsChoiceOf R ω) {f : Finset (Fin 6) → Label ρ k}
    (hf : ∀ s ∈ boundaryFaces Aᶜ Aᶜᶜ, s.card ≤ 4 → weight h S R 1 f s ≠ 0) :
    ∃ (Γ₀ : State M (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ))
      (hΓ₀ : UsesPalette Γ₀ ρ) (c₀ : ∀ κ, Fin (Module.finrank k (Γ₀.AssocSpace true κ))),
      ω.Contains Γ₀ ∧ IsLabelling hΓ₀ c₀ f := by
  classical
  let Γ : State M (⊥ : PreAbstractSimplicialComplex (Fin 6)) :=
    ⟨fun e => e.2.2.elim, fun t => t.2.2.2.elim, fun e => e.2.2.elim, fun t => t.2.2.2.elim⟩
  obtain ⟨Γ₀, hΓ₀, c₀, hΓ, -, hf₀⟩ := exists_state_of_weight_ne_zero h S (σ := 1)
    (D := Finset.univ.filter
      (· ∈ (omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ).faces))
    bot_le (fun s => by
      rw [Finset.mem_filter]
      exact ⟨fun hs => ⟨hs.2, id⟩, fun hs => ⟨Finset.mem_univ s, hs.1⟩⟩) hω (Γ₀ := Γ)
    (hΓ₀ := ⟨fun e => e.2.2.elim, fun t => t.2.2.2.elim⟩) (c₀ := fun κ => κ.2.2.2.2.elim)
    (f₀ := f) ⟨fun e => e.2.2.elim, fun t => t.2.2.2.elim, fun κ => κ.2.2.2.2.elim⟩
    ⟨fun e => e.2.2.elim, fun t => t.2.2.2.elim⟩ (fun _ _ => rfl) fun s hs => by
      have hL := (Finset.mem_filter.1 hs).2
      exact hf s ((mem_boundaryFaces_iff hL.1.1).2 hL) (card_le_four hL)
  exact ⟨Γ₀, hΓ₀, c₀, hΓ, hf₀⟩

/-- **The local identity of a move is the invariance under it.**  Let `A` be a set of vertices of
the 5-simplex.  In characteristic zero the official invariance of the state sum under the move that
exchanges the facets opposite to the vertices in `A` for the others is the local identity at the
other vertices, which are those of every facet of the first half. -/
theorem isLocalIdentity_compl_iff [CharZero k] (A : Finset (Fin 6)) :
    IsLocalIdentity h S Aᶜ ↔ IsMoveInvariant h S A := by
  have hA : omittingFaces Finset.univ A ⊓ omittingFaces Finset.univ Aᶜ =
      omittingFaces Finset.univ Aᶜ ⊓ omittingFaces Finset.univ Aᶜᶜ := by
    rw [compl_compl, inf_comm]
  constructor
  · intro H ω Γ₀
    obtain ⟨ρ, R, hω⟩ := exists_isChoiceOf h ω
    have hR := isComplete_iff.2 ⟨ω, hω⟩
    refine relativeStateSum_eq_of_bases h S hω hA fun c₀ => ?_
    by_cases hΓ : ω.Contains Γ₀
    · obtain ⟨X, ⟨hX, -⟩, -⟩ := hR.1 {0, 1} rfl M.tensorUnit h.isSimple_tensorUnit
      obtain ⟨f₀, hf₀⟩ := exists_isLabelling (usesPalette_of_contains hω hΓ) c₀
        fun _ => .inl ⟨X, R.obj_subset _ hX⟩
      have key := H ρ R hR f₀ fun s hs _ => weight_ne_zero h S hω hf₀ hΓ hs
      rw [compl_compl] at key
      exact (complexSum_interiorFaces_compl h S rfl hω hf₀ hΓ).symm.trans
        (key.trans (complexSum_interiorFaces_reverse h S hA hω hf₀ hΓ))
    · rw [relativeStateSum_eq_zero h S ω _ _ hΓ, relativeStateSum_eq_zero h S ω _ _ hΓ]
  · intro H ρ R hR f hf
    obtain ⟨ω, hω⟩ := isComplete_iff.1 hR
    obtain ⟨Γ₀, hΓ₀, c₀, hΓ, hf₀⟩ := exists_state_of_boundaryFaces h S hω hf
    rw [compl_compl]
    exact (complexSum_interiorFaces_compl h S rfl hω hf₀ hΓ).trans
      ((H ω Γ₀ _ _).trans (complexSum_interiorFaces_reverse h S hA hω hf₀ hΓ).symm)

end Published2.Links.LocalStateSum
