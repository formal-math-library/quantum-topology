import Canon.Lemmas.GroupTheory.TreeAction.StarHom
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.NielsenSchreier
import Mathlib.Algebra.Group.Finsupp
import Mathlib.GroupTheory.QuotientGroup.Defs

/-!
# The quotient of a star of groups by a common normal subgroup

A group acts on a tree with a star as quotient and a normal subgroup `N` is the stabiliser of
every edge of the star.  If the stabiliser of the centre is free modulo `N` and those of the tips
are cyclic, then the group modulo `N` is the free product of a free group and cyclic groups.

## Main results

* `TreeAction.exists_freeProduct_of_star`
-/

open MulAction Subgroup Function

namespace TreeAction

/-- A free group that is finitely generated has finitely many letters. -/
theorem finite_of_fg_freeGroup {X : Type*} (h : Group.FG (FreeGroup X)) : Finite X := by
  classical
  obtain ⟨S, hS, hfin⟩ := Group.fg_iff.1 h
  let φ : FreeGroup X →* Multiplicative (X →₀ ℤ) :=
    FreeGroup.lift fun x => Multiplicative.ofAdd (Finsupp.single x 1)
  let Y : Finset X := hfin.toFinset.biUnion fun s => (Multiplicative.toAdd (φ s)).support
  have key : ∀ g, (Multiplicative.toAdd (φ g)).support ⊆ Y := fun g => by
    induction (hS.symm ▸ mem_top g : g ∈ closure S) using closure_induction with
    | mem s hs => exact fun x hx => Finset.mem_biUnion.2 ⟨s, hfin.mem_toFinset.2 hs, hx⟩
    | one => simp
    | mul a b _ _ ha hb =>
      rw [map_mul, toAdd_mul]
      exact Finsupp.support_add.trans (Finset.union_subset ha hb)
    | inv a _ ha =>
      rw [map_inv, toAdd_inv, Finsupp.support_neg]
      exact ha
  refine Finite.of_injective (fun x : X => (⟨x, key (FreeGroup.of x) ?_⟩ : Y)) fun a b e =>
    congrArg Subtype.val e
  simp [φ]

variable {G V : Type} [Group G] [MulAction G V] {T : SimpleGraph V} {o : V} {J : Type}
  {u : J → V}

/-- **The quotient of a star.** -/
theorem exists_freeProduct_of_star (hT : T.IsTree)
    (hadj : ∀ (g : G) {x y}, T.Adj x y → T.Adj (g • x) (g • y))
    (hedge : ∀ ⦃x y⦄, T.Adj x y → ∃ (g : G) (j : J),
      g • o = x ∧ g • u j = y ∨ g • o = y ∧ g • u j = x)
    (hstar : ∀ j, T.Adj o (u j)) (ho : ∀ (g : G) j, g • u j ≠ o)
    (hu : ∀ (g : G) i j, g • u i = u j → i = j)
    {N : Subgroup G} [N.Normal] (hNo : ∀ g ∈ N, g • o = o)
    (hedgeN : ∀ j (g : G), g • o = o → g • u j = u j → g ∈ N)
    (z : J → G) (hz : ∀ j, z j • u j = u j) (hzgen : ∀ j (g : G), g • u j = u j → g ∈ zpowers (z j))
    (α : J → ℕ) (hα : ∀ j (m : ℤ), z j ^ m ∈ N ↔ (α j : ℤ) ∣ m)
    {X : Type} (ρ : G →* FreeGroup X) (hρN : ∀ g ∈ N, ρ g = 1)
    (hρ : ∀ g : G, g • o = o → ρ g = 1 → g ∈ N) (hG : Group.FG G) :
    ∃ (n : ℕ) (free : FreeGroup (Fin n) →* G ⧸ N), Injective free ∧
      free.range = (stabilizer G o).map (QuotientGroup.mk' N) ∧
      closure (Set.range free ∪ Set.range fun j => QuotientGroup.mk' N (z j)) = ⊤ ∧
      ∀ (P : Type) [Group P] (f : FreeGroup (Fin n) →* P) (C : J → P),
        (∀ j, C j ^ α j = 1) →
          ∃ φ : G ⧸ N →* P, φ.comp free = f ∧ ∀ j, φ (QuotientGroup.mk' N (z j)) = C j := by
  classical
  let π := QuotientGroup.mk' N
  have hπ : ∀ {g}, π g = 1 ↔ g ∈ N := fun {g} => QuotientGroup.eq_one_iff g
  let Q := (stabilizer G o).map π
  have hQ : ∀ g : G, g • o = o → π g ∈ Q := fun g hg => mem_map_of_mem π hg
  -- the centre is free modulo `N`
  let ρ' : G ⧸ N →* FreeGroup X := QuotientGroup.lift N ρ fun g hg => hρN g hg
  have hinj : Injective (ρ'.comp Q.subtype) := by
    refine (injective_iff_map_eq_one _).2 ?_
    rintro ⟨_, g, hg, rfl⟩ h
    exact Subtype.ext (hπ.2 (hρ g hg h))
  have : IsFreeGroup Q := IsFreeGroup.ofMulEquiv (MonoidHom.ofInjective hinj).symm
  -- every pair of maps of the vertex groups trivial on `N` extends
  have hext : ∀ {P : Type} [Group P] (f : Q →* P) (C : J → P), (∀ j, C j ^ α j = 1) →
      ∃ φ : G →* P, (∀ g ∈ N, φ g = 1) ∧
        (∀ g (hg : g • o = o), φ g = f ⟨π g, hQ g hg⟩) ∧
        ∀ j, z j • u j = u j → φ (z j) = C j := by
    intro P _ f C hC
    choose k hk using fun j g (hg : g • u j = u j) => mem_zpowers_iff.1 (hzgen j g hg)
    have hCk : ∀ j (a b : ℤ), z j ^ a * (z j ^ b)⁻¹ ∈ N → C j ^ a = C j ^ b := fun j a b h => by
      rw [← zpow_neg, ← zpow_add, hα, ← sub_eq_add_neg] at h
      obtain ⟨d, hd⟩ := h
      rw [show a = b + (α j : ℤ) * d by omega, zpow_add, zpow_mul, zpow_natCast, hC, one_zpow,
        mul_one]
    let F : G → P := fun g => if hg : g • o = o then f ⟨π g, hQ g hg⟩ else 1
    let Fu : J → G → P := fun j g => if hg : g • u j = u j then C j ^ k j g hg else 1
    obtain ⟨φ, hφo, hφu⟩ := exists_hom_of_star hT hadj hedge hstar ho hu F Fu
      (fun a b ha hb => by
        simp only [F, dif_pos ha, dif_pos hb, dif_pos (show (a * b) • o = o by rw [mul_smul, hb, ha])]
        rw [← map_mul]
        exact congrArg f (Subtype.ext (map_mul π a b)))
      (fun j a b ha hb => by
        have hab : (a * b) • u j = u j := by rw [mul_smul, hb, ha]
        simp only [Fu, dif_pos ha, dif_pos hb, dif_pos hab]
        rw [← zpow_add]
        refine hCk j _ _ ?_
        rw [zpow_add, hk, hk, hk, mul_inv_cancel]
        exact one_mem N)
      fun j a ha ha' => by
        have haN := hedgeN j a ha ha'
        simp only [F, Fu, dif_pos ha, dif_pos ha']
        rw [show (⟨π a, hQ a ha⟩ : Q) = 1 from Subtype.ext (hπ.2 haN), map_one,
          ← zpow_zero (C j)]
        refine (hCk j _ _ ?_).symm
        rw [hk, zpow_zero, inv_one, mul_one]
        exact haN
    refine ⟨φ, fun g hg => ?_, fun g hg => by simp only [hφo g hg, F, dif_pos hg],
      fun j hj => ?_⟩
    · simp only [hφo g (hNo g hg), F, dif_pos (hNo g hg)]
      rw [show (⟨π g, hQ g (hNo g hg)⟩ : Q) = 1 from Subtype.ext (hπ.2 hg), map_one]
    · simp only [hφu j _ hj, Fu, dif_pos hj]
      refine (hCk j _ 1 ?_).trans (zpow_one _)
      rw [hk, zpow_one, mul_inv_cancel]
      exact one_mem N
  -- so it is finitely generated
  obtain ⟨ret, -, hret, -⟩ := hext (MonoidHom.id Q) (fun _ => 1) fun j => one_pow _
  have hretsurj : Surjective ret := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨g, hret g hg⟩
  have := finite_of_fg_freeGroup (X := IsFreeGroup.Generators Q)
    (Group.fg_of_surjective (f := (IsFreeGroup.toFreeGroup Q).toMonoidHom.comp ret)
      ((IsFreeGroup.toFreeGroup Q).surjective.comp hretsurj))
  let e : FreeGroup (Fin (Nat.card (IsFreeGroup.Generators Q))) ≃* Q :=
    (FreeGroup.freeGroupCongr (Finite.equivFin _).symm).trans (IsFreeGroup.toFreeGroup Q).symm
  refine ⟨_, Q.subtype.comp e.toMonoidHom, Subtype.val_injective.comp e.injective, ?_, ?_,
    fun P _ f C hC => ?_⟩
  · rw [MonoidHom.range_eq_map, ← map_map, ← MonoidHom.range_eq_map,
      MonoidHom.range_eq_top.2 e.surjective, ← MonoidHom.range_eq_map, range_subtype]
  · refine eq_top_iff.2 fun y _ => ?_
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    refine show g ∈ (closure _).comap π from ?_
    refine (closure_le (K := (closure _).comap π)).2 ?_
      (closure_stabilizers_of_star hT hedge ho hu ▸ mem_top g)
    rintro a (ha | ha)
    · exact subset_closure (.inl ⟨e.symm ⟨π a, hQ a ha⟩, by simp⟩)
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.1 ha
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 (hzgen j a hj)
      show π (z j ^ m) ∈ closure _
      rw [map_zpow]
      exact zpow_mem (subset_closure (.inr ⟨j, rfl⟩)) m
  · obtain ⟨φ, hφN, hφo, hφu⟩ := hext (f.comp e.symm.toMonoidHom) C hC
    refine ⟨QuotientGroup.lift N φ fun g hg => hφN g hg, MonoidHom.ext fun w => ?_, fun j => ?_⟩
    · obtain ⟨g, hg, hgw⟩ := (e w).2
      show (QuotientGroup.lift N φ fun g hg => hφN g hg) (e w : G ⧸ N) = f w
      rw [← hgw]
      refine (hφo g hg).trans ?_
      show f (e.symm ⟨π g, _⟩) = f w
      rw [show (⟨π g, hQ g hg⟩ : Q) = e w from Subtype.ext hgw, e.symm_apply_apply]
    · exact hφu j (hz j)

end TreeAction
