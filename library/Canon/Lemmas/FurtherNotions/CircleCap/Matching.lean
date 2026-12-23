/-
Quasi-isomorphisms from a pairing of surfaces.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Partner
import Canon.Lemmas.FurtherNotions.CircleCap.Triangular

/-!
# Quasi-isomorphisms from a pairing of surfaces

The surfaces with a partner cancel.  So a complex that contains the other surfaces of the kind, up
to those where the edge of the pairing is missing, is quasi-isomorphic to the chains of all surfaces
of the kind.

## Main results

* `FurtherNotions.CircleCap.IsPairing.isHomologyIso`: the quasi-isomorphism.
-/

universe w u

noncomputable section

namespace FurtherNotions.CircleCap.IsPairing

open ChainFactorization List
open ChainFactorization.CellList (boundaryChain)

variable {K : Type w} [Field K] [CharZero K] {L : Type u} {d : ℤ} {α β : OpenClosedBoundary L}
  {S : Type*} [SMul (Equiv.Perm ℕ) S] {M : CellList α β → S → Prop}
  {E : CellList α β → S → ℕ → Prop} {V : CellList α β → S → ℕ → ℕ → Prop} {W : Type*}
  [LinearOrder W] {rank : CellList α β → S → W} (h : IsPairing K d M E V rank)
  (hβ : β.numClosed = 0)

include h

omit [CharZero K] in
/-- The surfaces without the edge of the pairing are not merged. -/
theorem mergeMap_eq_zero {κ : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β}
    (hκ : ∀ (l : CellList α β) (s : S), M l s → κ (chainClass K d l) = mergeAt K d M E l)
    {x : SurfaceChains K d α β} (hx : x ∈ chainsOf K d fun l s => M l s ∧ ∀ r, ¬ E l s r) :
    κ x = 0 := by
  exact (chainsOf_le_iff.2 fun l s hl => (hκ l s hl.1).trans (h.mergeAt_eq_zero hl.1 hl.2) :
    _ ≤ LinearMap.ker κ) hx

variable [WellFoundedLT W]

include hβ

/-- The merge of the boundary is injective on the chains of the surfaces where the edge of the
pairing is missing. -/
theorem eq_zero_of_mergeMap {κ : SurfaceChains K d α β →ₗ[K] SurfaceChains K d α β}
    (hκ : ∀ (l : CellList α β) (s : S), M l s → κ (chainClass K d l) = mergeAt K d M E l)
    {x : SurfaceChains K d α β} (hx : x ∈ chainsOf K d fun l s => M l s ∧ ∃ b c, V l s b c)
    (hx₀ : κ (boundaryChain K d α β x) = 0) : x = 0 := by
  let I := {x : CellList α β × S // M x.1 x.2 ∧ ∃ b c, V x.1 x.2 b c}
  have hI : chainsOf K d (fun l s => M l s ∧ ∃ b c, V l s b c) ≤
      Submodule.span K (Set.range fun i : I => chainClass K d i.1.1) :=
    chainsOf_le_iff.2 fun l s hl => Submodule.subset_span ⟨⟨(l, s), hl⟩, rfl⟩
  refine eq_zero_of_triangular (I := I) (e := fun i => chainClass K d i.1.1)
    (rank := fun i => rank i.1.1 i.1.2) (f := κ ∘ₗ boundaryChain K d α β) (fun i => ?_)
    (hI hx) hx₀
  obtain ⟨⟨l, s⟩, hl, b, c, hv⟩ := i
  obtain ⟨t, r, ht⟩ := h.exists_isPartner_of_missing hβ hl hv
  obtain ⟨u, hu⟩ := ht.mergeAt_eq
  obtain ⟨v, hv'⟩ := ht.boundary_mem
  refine ⟨v * u, ?_⟩
  have e : (κ ∘ₗ boundaryChain K d α β) (chainClass K d l) - (v * u) • chainClass K d l =
      κ (boundaryChain K d α β (chainClass K d l) - ((v : ℤ) : K) • chainClass K d t) := by
    rw [map_sub, map_smul, hκ t s ht.right, hu, chains_smul_smul, ← chains_unit_smul,
      Units.val_mul, Int.cast_mul]
    rfl
  rw [e]
  refine (Submodule.span_le (p := Submodule.comap κ (Submodule.span K _))).2 ?_ hv'
  rintro _ ⟨t', p, q, b', c', h₁, h₂, h₃, h₄, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, hκ t' s h₁]
  by_cases hr : ∃ r, E t' s r
  · obtain ⟨r', hr'⟩ := hr
    obtain ⟨l', b₁, c₁, h'⟩ := h.exists_isPartner_of_edge hβ h₁ hr'
    obtain ⟨u', hu'⟩ := h'.mergeAt_eq
    rw [hu']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨(l', s), h'.left, b₁, c₁, h'.missing⟩,
      h.rank_lt hl hv h₁ h₂ h₃ h₄ h'.edge h'.left h'.missing h'.isChord, rfl⟩)
  · rw [h.mergeAt_eq_zero h₁ (not_exists.1 hr)]
    exact zero_mem _

/-- The surfaces without the edge of the pairing and the boundaries of those where it is missing
generate all chains of the kind. -/
theorem chainsOf_le : chainsOf K d M ≤
    (chainsOf K d fun l s => M l s ∧ ∃ b c, V l s b c).map (boundaryChain K d α β) ⊔
      chainsOf K d fun l s => M l s ∧ ∀ r, ¬ E l s r := by
  set N := (chainsOf K d fun l s => M l s ∧ ∃ b c, V l s b c).map (boundaryChain K d α β) ⊔
    chainsOf K d fun l s => M l s ∧ ∀ r, ¬ E l s r with hN
  have mem {t : CellList α β} {s : S} (ht : M t s)
      (h' : ∀ {l b c r}, IsPartner K d M E V s b c r l t → chainClass K d t ∈ N) :
      chainClass K d t ∈ N := by
    by_cases hr : ∃ r, E t s r
    · obtain ⟨r, hr⟩ := hr
      obtain ⟨l, b, c, h₁⟩ := h.exists_isPartner_of_edge hβ ht hr
      exact h' h₁
    · exact Submodule.mem_sup_right (chainClass_mem_chainsOf ⟨ht, not_exists.1 hr⟩)
  have key (w : W) : ∀ {l t : CellList α β} {s : S} {b c r : ℕ},
      IsPartner K d M E V s b c r l t → rank l s = w → chainClass K d t ∈ N := by
    induction w using WellFoundedLT.induction with
    | ind w ih =>
      rintro l t s b c r hp rfl
      obtain ⟨u, hu⟩ := hp.boundary_mem
      have h₁ : chordChains K d M l.next l.opposite s b c ≤ N := by
        refine Submodule.span_le.2 ?_
        rintro _ ⟨t', p, q, b', c', h₁, h₂, h₃, h₄, rfl⟩
        exact mem h₁ fun h' => ih _ (h.rank_lt hp.left hp.missing h₁ h₂ h₃ h₄ h'.edge h'.left
          h'.missing h'.isChord) h' rfl
      have h₂ : boundaryChain K d α β (chainClass K d l) ∈ N :=
        Submodule.mem_sup_left (Submodule.mem_map_of_mem
          (chainClass_mem_chainsOf ⟨hp.left, b, c, hp.missing⟩))
      have h₃ := N.sub_mem h₂ (h₁ hu)
      rw [sub_sub_cancel] at h₃
      rw [exists_unit_smul (x := ((u : ℤ) : K) • chainClass K d t) rfl]
      exact N.smul_mem _ h₃
  exact chainsOf_le_iff.2 fun t s ht => mem ht fun h' => key _ h' rfl

/-- **The surfaces with a partner cancel**: an injective chain map, up to the sign `ε`, whose image
is generated by the surfaces without the edge of the pairing, and by all of them up to those where
it is missing, is a quasi-isomorphism to the chains of all surfaces of the kind. -/
theorem isHomologyIso {N : Type*} [AddCommGroup N] [Module K N] {dN : N →ₗ[K] N}
    {ι : N →ₗ[K] SurfaceChains K d α β} (ε : ℤˣ)
    (hι : ∀ x, ι (dN x) = (((ε : ℤ) : K) • boundaryChain K d α β) (ι x))
    (hi : Function.Injective ι) (hr : ∀ x, ι x ∈ chainsOf K d fun l s => M l s ∧ ∀ r, ¬ E l s r)
    (hc : (chainsOf K d fun l s => M l s ∧ ∀ r, ¬ E l s r) ≤
      (chainsOf K d fun l s => M l s ∧ ∃ b c, V l s b c) ⊔ LinearMap.range ι) :
    IsHomologyIso dN ((((ε : ℤ) : K) • boundaryChain K d α β).restrict
        fun _ hx => (chainsOf K d M).smul_mem _ (h.boundary_mem_chainsOf hβ hx))
      (ι.codRestrict (chainsOf K d M) fun x => chainsOf_and_le _ (hr x)) := by
  obtain ⟨κ, hκ⟩ := h.exists_mergeMap hβ
  have hε (x : SurfaceChains K d α β) : ((ε : ℤ) : K) • (((ε : ℤ) : K) • x) = x :=
    (exists_unit_smul rfl).symm
  refine isHomologyIso_of_matching (κ := κ) (fun x => ?_) hι hi _ _ (chainsOf_and_le _)
    ((h.chainsOf_le hβ).trans (sup_le ?_ ?_)) (fun x => h.mergeMap_eq_zero hκ (hr x))
    fun a ha h' => h.eq_zero_of_mergeMap hβ hκ ha ?_
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, boundaryChain_boundaryChain]
    exact hε 0
  · rintro _ ⟨a, ha, rfl⟩
    exact Submodule.mem_sup_left (Submodule.mem_sup_right
      ⟨((ε : ℤ) : K) • a, Submodule.smul_mem _ _ ha, by simp [hε]⟩)
  · exact hc.trans (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
  · rw [← hε (κ _), ← map_smul]
    exact (congrArg _ h').trans (chains_smul_zero _)

end FurtherNotions.CircleCap.IsPairing

end
