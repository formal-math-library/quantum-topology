/-
Full quasiconvex enlargements.
-/
import Canon.Lemmas.GroupTheory.Quasiconvex.Enlargement.Amalgam

/-!
# Full quasiconvex enlargements

Let a word-hyperbolic group act on a set with finitely many orbits, quasiconvex stabilisers with
separable quasiconvex subgroups, and finite intersections of two stabilisers.  A quasiconvex
subgroup that misses an element is contained in a quasiconvex subgroup that still misses it and
meets every stabiliser in a finite set or in a subgroup of finite index.  One orbit at a time is
repaired by joining a deep piece of its stabiliser.

## Main results

* `Subgroup.IsQuasiconvex.exists_full_enlargement`
-/

namespace Subgroup

open MulAction SimpleGraph DehnFilling

variable {G : Type*} [Group G] {S : Set G} {α : Type*} [MulAction G α]


/-- Whether `L` meets a stabiliser in finite index does not change along an orbit of `L`. -/
theorem relIndex_stabilizer_smul {L : Subgroup G} {x : G} (hx : x ∈ L) (b : α) :
    L.relIndex (stabilizer G (x • b)) = L.relIndex (stabilizer G b) := by
  have h : L.map (MulAut.conj x).toMonoidHom = L := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact L.mul_mem (L.mul_mem hx hz) (L.inv_mem hx)
    · intro hy
      exact ⟨x⁻¹ * y * x, L.mul_mem (L.mul_mem (L.inv_mem hx) hy) hx, by simp [mul_assoc]⟩
  conv_lhs => rw [stabilizer_smul_eq_stabilizer_map_conj x b, ← h]
  exact relIndex_map_map_of_injective _ _ (MulAut.conj x).injective

/-- A subgroup of finite index of a stabiliser that contains the common part with `L` and has no
short element outside `L`. -/
theorem IsQuasiconvex.exists_deep_piece (hG : Group.IsWordHyperbolic G) (hS : closure S = ⊤)
    (hfin : S.Finite) {L P : Subgroup G} (hL : L.IsQuasiconvex S) (hP : P.IsQuasiconvex S)
    (hsep : Group.HasSeparableQuasiconvexSubgroups P) (M : ℕ) :
    ∃ A : Subgroup G, A ≤ P ∧ L ⊓ P ≤ A ∧ A.relIndex P ≠ 0 ∧ ∀ x ∈ A, x ∉ L →
      M < (mulCayley S).dist 1 x := by
  obtain ⟨k, hk⟩ := exists_isCentredHyperbolic_mulCayley hG hfin hS
  obtain ⟨T, hT, hTg, -⟩ := hP.exists_comparison hS hfin
  have hDq : ((L ⊓ P).subgroupOf P).IsQuasiconvex T :=
    (hL.inf hS hfin hk hP).subgroupOf hG hS hfin hP inf_le_right hT hTg
  set F := {x : P | (mulCayley S).dist 1 (x : G) ≤ M ∧ (x : G) ∉ L}
  have hF : F.Finite := ((finite_setOf_dist_mulCayley_le hS hfin 1 M).preimage
    Subtype.val_injective.injOn).subset fun x hx => hx.1
  have hex : ∀ x : F, ∃ N : Subgroup P, N.FiniteIndex ∧ (L ⊓ P).subgroupOf P ≤ N ∧ (x : P) ∉ N :=
    fun x => hsep T hT hTg _ hDq x fun h => x.2.2 (mem_subgroupOf.1 h).1
  choose N hN hle hnot using hex
  have : Finite F := hF.to_subtype
  have hN₀ : (⨅ x, N x).FiniteIndex := finiteIndex_iInf hN
  refine ⟨(⨅ x, N x).map P.subtype, map_subtype_le _, fun y hy => ?_, ?_, ?_⟩
  · exact ⟨⟨y, hy.2⟩, mem_iInf.2 fun x => hle x hy, rfl⟩
  · rw [relIndex, Subgroup.subgroupOf, comap_map_eq_self_of_injective P.subtype_injective]
    exact hN₀.index_ne_zero
  · rintro _ ⟨y, hy, rfl⟩ hyL
    by_contra hM
    exact hnot ⟨y, not_lt.1 hM, hyL⟩ (mem_iInf.1 hy _)

variable [Finite (orbitRel.Quotient G α)]

/-- **Full quasiconvex enlargement.** In a word-hyperbolic group with an almost malnormal family of
quasiconvex stabilisers whose quasiconvex subgroups are separable, a quasiconvex subgroup missing
`g` is contained in a quasiconvex subgroup missing `g` that meets each stabiliser in a finite set
or in a subgroup of finite index. -/
theorem IsQuasiconvex.exists_full_enlargement (hG : Group.IsWordHyperbolic G)
    (hS : closure S = ⊤) (hfin : S.Finite) (hqc : ∀ a : α, (stabilizer G a).IsQuasiconvex S)
    (hmal : ∀ a b : α, a ≠ b → ((stabilizer G a ⊓ stabilizer G b : Subgroup G) : Set G).Finite)
    (hsep : ∀ a : α, Group.HasSeparableQuasiconvexSubgroups (stabilizer G a))
    {L : Subgroup G} (hL : L.IsQuasiconvex S) {g : G} (hg : g ∉ L) :
    ∃ L' : Subgroup G, L ≤ L' ∧ L'.IsQuasiconvex S ∧ g ∉ L' ∧
      ∀ a : α, ((stabilizer G a ⊓ L' : Subgroup G) : Set G).Finite ∨
        L'.relIndex (stabilizer G a) ≠ 0 := by
  classical
  obtain ⟨δ₀, -, hδ₀⟩ := exists_fourPoint_wordMetric hG hS hfin
  obtain ⟨δ, hδ⟩ : ∃ δ : ℕ, ∀ x y z w : G,
      (mulCayley S).dist x z + (mulCayley S).dist y w ≤ max ((mulCayley S).dist x y +
        (mulCayley S).dist z w) ((mulCayley S).dist x w + (mulCayley S).dist y z) + δ :=
    ⟨⌈δ₀⌉₊, fun x y z w => by
      exact_mod_cast (hδ₀ x y z w).trans (add_le_add le_rfl (Nat.le_ceil δ₀))⟩
  suffices key : ∀ F : Finset α, ∀ L : Subgroup G, L.IsQuasiconvex S → g ∉ L →
      (∀ b : α, ((L ⊓ stabilizer G b : Subgroup G) : Set G).Infinite →
        L.relIndex (stabilizer G b) = 0 → ∃ x ∈ L, x⁻¹ • b ∈ F) →
      ∃ L' : Subgroup G, L ≤ L' ∧ L'.IsQuasiconvex S ∧ g ∉ L' ∧
        ∀ a : α, ((stabilizer G a ⊓ L' : Subgroup G) : Set G).Finite ∨
          L'.relIndex (stabilizer G a) ≠ 0 by
    obtain ⟨F, hF, hcover⟩ := hL.exists_finite_cover_infinite hS hfin hδ hqc
    exact key hF.toFinset L hL hg fun b hb _ =>
      (hcover b hb).imp fun x hx => ⟨hx.1, hF.mem_toFinset.2 hx.2⟩
  intro F
  induction F using Finset.induction_on with
  | empty =>
    intro L hL hg hF
    refine ⟨L, le_rfl, hL, hg, fun a => or_iff_not_imp_left.2 fun hinf hzero => ?_⟩
    obtain ⟨x, -, hx⟩ := hF a (by rwa [inf_comm]) hzero
    simp at hx
  | @insert a F _ ih =>
    intro L hL hg hF
    have hinv : ∀ (J : Subgroup G) (y : G) (b : α), y ∈ J →
        ((J ⊓ stabilizer G b : Subgroup G) : Set G).Infinite → J.relIndex (stabilizer G b) = 0 →
        ((J ⊓ stabilizer G (y • b) : Subgroup G) : Set G).Infinite ∧
          J.relIndex (stabilizer G (y • b)) = 0 := fun J y b hy hinf hzero =>
      ⟨fun hfinite => hinf (by simpa using finite_inf_stabilizer_smul (inv_mem hy) hfinite),
        by rwa [relIndex_stabilizer_smul hy]⟩
    by_cases hbad : ((L ⊓ stabilizer G a : Subgroup G) : Set G).Infinite ∧
        L.relIndex (stabilizer G a) = 0
    swap
    · refine ih L hL hg fun b hinf hzero => ?_
      obtain ⟨x, hx, hxF⟩ := hF b hinf hzero
      rcases Finset.mem_insert.1 hxF with h | h
      · exact absurd (h ▸ hinv L x⁻¹ b (inv_mem hx) hinf hzero) hbad
      · exact ⟨x, hx, h⟩
    obtain ⟨M, hM⟩ := exists_amalgam_bound hG hS hfin hqc hmal hL hg a
    obtain ⟨A, hAP, hDA, hidx, hlong⟩ :=
      hL.exists_deep_piece hG hS hfin (hqc a) (hsep a) M
    obtain ⟨hJ, hgJ, hnew⟩ := hM A hAP hDA hidx hlong
    have hmono : ∀ {b : α}, (L ⊔ A).relIndex (stabilizer G b) = 0 →
        L.relIndex (stabilizer G b) = 0 := fun h =>
      relIndex_eq_zero_of_le_left (le_sup_left (a := L)) h
    have ha : (L ⊔ A).relIndex (stabilizer G a) ≠ 0 := fun h =>
      hidx (relIndex_eq_zero_of_le_left (le_sup_right (b := A)) h)
    obtain ⟨L', hle, hL'⟩ := ih (L ⊔ A) hJ hgJ fun b hinf hzero => by
      obtain ⟨y, hy, hcase⟩ := hnew b hinf
      obtain ⟨hinf', hzero'⟩ := hinv _ y⁻¹ b (inv_mem hy) hinf hzero
      rcases hcase with h | h
      · exact absurd (h ▸ hzero') ha
      obtain ⟨x, hx, hxF⟩ := hF _ h (hmono hzero')
      rcases Finset.mem_insert.1 hxF with h' | h'
      · exact absurd
          (h' ▸ (hinv _ x⁻¹ _ (inv_mem (le_sup_left (a := L) hx)) hinf' hzero').2) ha
      · exact ⟨y * x, mul_mem hy (le_sup_left (a := L) hx), by rwa [mul_inv_rev, mul_smul]⟩
    exact ⟨L', (le_sup_left (a := L)).trans hle, hL'⟩

end Subgroup
